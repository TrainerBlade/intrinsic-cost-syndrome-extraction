import C3.New.X22Data
import C3.New.X22Split
import C3.New.X22Specialization
import C3.New.OddIndex

/-!
# X22 · the named generators are reductions of the cited generators

Dinur et al. (arXiv:2111.04808v2, §6.2, pp. 27–30) take a nonsquare `ε` of `F_q`, the ring
`R = F_q[y, 1/y, 1/(1+y)]`, the quaternion algebra `A(R) = R + Rα + Rz + Rαz` with `α² = ε`,
`z² = 1 + y`, `zα = -αz`, the group `G(R) = A(R)ˣ / Rˣ`, the torus `T = F_q[α]ˣ / F_qˣ`,
`b = 1 - (1+y)⁻¹ z`, `b' = α b`, and the sets `A = {t b t⁻¹}` and `B = {t b' t⁻¹}`.

This module builds these objects with `q = p` for an arbitrary field `K` of size `p` and an arbitrary
nonsquare `ε`, and proves the following.

* `orderOf_citedB`: every element of `B` has order two in `G(R)` (Claim 6.5(i) for `B`).
* `redG`: for `u ≠ 0` with `u² ≠ 1` and `α₀² = ε` in a field `F ⊇ K`, the reduction `y ↦ (u² - 1)⁻¹`
  followed by the splitting `α ↦ diag(α₀, -α₀)`, `z ↦ splitZ u` gives a homomorphism `G(R) → PGL₂(F)`.
* `redG_mk_eq_one`: its kernel is the congruence kernel, the classes whose three non-central
  coordinates reduce to zero.  `ev_surjective`: for the data of a member the residue field is `F`.
* `Data.identify`: for every `d : Data p j` with `p` an odd prime power and `j > 2` even, every field
  `K ⊆ F` with `p` elements and every nonsquare `ε` of `K`, the images of `A` and `B` are the images
  in `PGL₂(F)` of the named families `d.family` and `d.inverter * d.family` of `PSL₂(F)`, and the
  same holds for the subgroups `Γ = ⟨A⟩` and `Γ' = ⟨B⟩`.  `C3.X22.identification` packages this for
  all odd prime powers `p` and all even `j > 2`, with the coefficient field taken inside `F`.
* The map `PSL₂(F) → PGL₂(F)` is Mathlib's injective `ProjectiveSpecialLinearGroup.toPGL`, so the
  equalities identify the reduced cited sets with the named sets themselves.
* `redG_z_mem_PSL_iff`: the reduction of the class of `z` lies in `PSL₂(F)` exactly when
  `-(u² - 1)` is a square, so `G(R) → PGL₂(F)` need not land in `PSL₂(F)`.  The natural
  congruence map then does not satisfy the hypothesis of the cited Claim 6.6(iv)–(v), an
  epimorphism `G(R) → PSL₂`.
* `cited_odd_obstruction`: for `|K| ≡ 1 (mod 4)` and odd `j`, under every ring homomorphism
  `A(R) → M₂(L)` over `K` with `|L| = p^j`, no conjugate of the image of `b` lies in `PSL₂(L)` together
  with a conjugate of the image of `b'`.

The Ramanujan property of the resulting Cayley graphs is not proved here.
-/

open Polynomial Matrix
open scoped MatrixGroups

namespace C3.X22.Cited
noncomputable section

/-! ## The ring `R = K[y, 1/y, 1/(1+y)]` -/

section Ring
variable (K : Type) [Field K]

/-- `R = K[y, 1/y, 1/(1+y)]` -/
abbrev Rloc := Localization.Away (X * (X + 1) : K[X])

/-- the variable `y` of `R` -/
def y : Rloc K := algebraMap K[X] (Rloc K) X

instance : IsDomain (Rloc K) :=
  IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero X_ne_zero (X_add_C_ne_zero 1)))

theorem isUnit_prod : IsUnit (y K * (y K + 1)) := by
  have := IsLocalization.Away.algebraMap_isUnit (S := Rloc K) (X * (X + 1) : K[X])
  simpa [y, map_mul, map_add, map_one] using this

theorem isUnit_y : IsUnit (y K) := isUnit_of_mul_isUnit_left (isUnit_prod K)

theorem isUnit_one_add_y : IsUnit (1 + y K) := by
  simpa only [add_comm] using isUnit_of_mul_isUnit_right (isUnit_prod K)

/-- `w = (1+y)⁻¹` -/
def w : Rloc K := ↑(isUnit_one_add_y K).unit⁻¹

theorem w_mul : w K * (1 + y K) = 1 := (isUnit_one_add_y K).val_inv_mul

theorem one_sub_w : 1 - w K = y K * w K := by
  have := w_mul K
  linear_combination -this

theorem isUnit_yw : IsUnit (y K * w K) :=
  (isUnit_y K).mul (isUnit_one_add_y K).unit⁻¹.isUnit

end Ring

/-! ## The algebra `A(R)`, the group `G(R)` and the sets `A` and `B` -/

section Algebra
variable (K : Type) [Field K] (ε : K)

/-- `A(R)` with `α = i`, `z = j`, `αz = k`: Mathlib's `ℍ[R, ε, 0, 1 + y]`. -/
abbrev Alg := QuaternionAlgebra (Rloc K) (algebraMap K (Rloc K) ε) 0 (1 + y K)

/-- the central units, the image of `Rˣ` -/
def central : Subgroup (Alg K ε)ˣ :=
  (Units.map (algebraMap (Rloc K) (Alg K ε)).toMonoidHom).range

instance : (central K ε).Normal := by
  constructor
  rintro _ ⟨r, rfl⟩ g
  refine ⟨r, ?_⟩
  apply Units.ext
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Units.val_mul]
  rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]

/-- `G(R) = A(R)ˣ / Rˣ` -/
abbrev Grp := (Alg K ε)ˣ ⧸ central K ε

/-- the inverse of the norm `y/(1+y)` of `b` -/
def v : Rloc K := ↑(isUnit_yw K).unit⁻¹

theorem v_mul : v K * (y K * w K) = 1 := (isUnit_yw K).val_inv_mul

/-- `z` -/
def zElt : Alg K ε := ⟨0, 0, 1, 0⟩

/-- `b = 1 - (1+y)⁻¹ z` -/
def bElt : Alg K ε := ⟨1, 0, -w K, 0⟩

/-- `b⁻¹ = ((1+y)/y) (1 + (1+y)⁻¹ z)` -/
def bInvElt : Alg K ε := ⟨v K, 0, v K * w K, 0⟩

theorem b_mul_bInv : bElt K ε * bInvElt K ε = 1 := by
  have h1 := w_mul K
  have h2 := v_mul K
  ext
  · simp [bElt, bInvElt]
    linear_combination (-(v K + v K * w K)) * h1 + h2
  all_goals simp [bElt, bInvElt]; try ring

theorem bInv_mul_b : bInvElt K ε * bElt K ε = 1 := by
  have h1 := w_mul K
  have h2 := v_mul K
  ext
  · simp [bElt, bInvElt]
    linear_combination (-(v K + v K * w K)) * h1 + h2
  all_goals simp [bElt, bInvElt]; try ring

/-- `b` as a unit -/
def bU : (Alg K ε)ˣ := ⟨bElt K ε, bInvElt K ε, b_mul_bInv K ε, bInv_mul_b K ε⟩

variable {K ε}

theorem ne_zero_of_nonsquare (hε : ¬ IsSquare ε) : ε ≠ 0 := fun h => hε ⟨0, by simp [h]⟩

/-- `α` with `α² = ε` -/
def αElt : Alg K ε := ⟨0, 1, 0, 0⟩

/-- `α` as a unit -/
def αU (hε : ε ≠ 0) : (Alg K ε)ˣ where
  val := αElt
  inv := ⟨0, algebraMap K (Rloc K) ε⁻¹, 0, 0⟩
  val_inv := by
    ext <;> simp [αElt, ← map_mul, hε]
  inv_val := by
    ext <;> simp [αElt, ← map_mul, hε]

theorem norm_ne_zero (hε : ¬ IsSquare ε) {c d : K} (h : (c, d) ≠ (0, 0)) :
    c ^ 2 - ε * d ^ 2 ≠ 0 := by
  intro e
  by_cases hd : d = 0
  · subst hd
    apply h
    simp only [Prod.mk.injEq, and_true]
    simpa using e
  · apply hε
    refine ⟨c / d, ?_⟩
    field_simp
    linear_combination -e

/-- the torus element `c + d α` for `(c, d) ≠ (0, 0)`; its class in `G(R)` lies in `T` -/
def torU (hε : ¬ IsSquare ε) (c d : K) (h : (c, d) ≠ (0, 0)) : (Alg K ε)ˣ where
  val := ⟨algebraMap K (Rloc K) c, algebraMap K (Rloc K) d, 0, 0⟩
  inv := ⟨algebraMap K (Rloc K) (c / (c ^ 2 - ε * d ^ 2)),
    algebraMap K (Rloc K) (-d / (c ^ 2 - ε * d ^ 2)), 0, 0⟩
  val_inv := by
    have hn := norm_ne_zero hε h
    ext <;> simp [← map_mul, ← map_add] <;> field_simp <;> ring
  inv_val := by
    have hn := norm_ne_zero hε h
    ext <;> simp [← map_mul, ← map_add] <;> field_simp <;> ring

/-- `A = {t b t⁻¹ : t ∈ T}` -/
def citedA (hε : ¬ IsSquare ε) : Set (Grp K ε) :=
  {g | ∃ (c d : K) (h : (c, d) ≠ (0, 0)),
    g = QuotientGroup.mk (torU hε c d h * bU K ε * (torU hε c d h)⁻¹)}

/-- `B = {t b' t⁻¹ : t ∈ T}` with `b' = α b` -/
def citedB (hε : ¬ IsSquare ε) : Set (Grp K ε) :=
  {g | ∃ (c d : K) (h : (c, d) ≠ (0, 0)),
    g = QuotientGroup.mk (torU hε c d h * (αU (ne_zero_of_nonsquare hε) * bU K ε) *
      (torU hε c d h)⁻¹)}

/-! ### Claim 6.5(i) for `B` -/

theorem αb_val (hε : ε ≠ 0) :
    ((αU hε * bU K ε : (Alg K ε)ˣ) : Alg K ε) = ⟨0, 1, 0, -w K⟩ := by
  change αElt * bElt K ε = _
  ext <;> simp [αElt, bElt]

/-- `b'² = ε y / (1 + y)` is central. -/
theorem αb_sq (hε : ε ≠ 0) :
    ((αU hε * bU K ε : (Alg K ε)ˣ) : Alg K ε) * ((αU hε * bU K ε : (Alg K ε)ˣ) : Alg K ε) =
      algebraMap (Rloc K) (Alg K ε) (algebraMap K (Rloc K) ε * (y K * w K)) := by
  rw [αb_val, QuaternionAlgebra.algebraMap_eq, ← one_sub_w]
  have h1 := w_mul K
  ext
  · simp
    linear_combination (-(algebraMap K (Rloc K) ε * w K)) * h1
  all_goals simp

theorem mem_central_iff (x : (Alg K ε)ˣ) :
    x ∈ central K ε → (x : Alg K ε).imI = 0 ∧ (x : Alg K ε).imJ = 0 ∧ (x : Alg K ε).imK = 0 := by
  rintro ⟨r, rfl⟩
  simp [QuaternionAlgebra.algebraMap_eq]

/-- **Claim 6.5(i) for `B`**: every element of `B` has order two in `G(R)`. -/
theorem orderOf_citedB (hε : ¬ IsSquare ε) {g : Grp K ε} (hg : g ∈ citedB hε) :
    orderOf g = 2 := by
  obtain ⟨c, d, h, rfl⟩ := hg
  have hε0 := ne_zero_of_nonsquare hε
  set t := torU hε c d h
  set b' := αU hε0 * bU K ε
  have hu : IsUnit (algebraMap K (Rloc K) ε * (y K * w K)) :=
    ((IsUnit.mk0 ε hε0).map (algebraMap K (Rloc K))).mul (isUnit_yw K)
  have hsq : b' ^ 2 ∈ central K ε := by
    refine ⟨hu.unit, Units.ext ?_⟩
    rw [sq, Units.val_mul, αb_sq]
    rfl
  apply orderOf_eq_prime
  · rw [← QuotientGroup.mk_pow, conj_pow, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      (QuotientGroup.eq_one_iff _).mpr hsq, mul_one, QuotientGroup.mk_inv, mul_inv_cancel]
  · intro h1
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, conj_eq_one_iff,
      QuotientGroup.eq_one_iff] at h1
    have := (mem_central_iff _ h1).1
    rw [αb_val] at this
    exact one_ne_zero this

end Algebra

/-! ## Reduction modulo the prime of `y₀` -/

section Reduction
variable {K : Type} [Field K] {F : Type} [Field F] [Algebra K F]

theorem unit_at {y₀ : F} (h0 : y₀ ≠ 0) (h1 : 1 + y₀ ≠ 0) :
    IsUnit ((Polynomial.aeval y₀ : K[X] →ₐ[K] F).toRingHom (X * (X + 1))) := by
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_X, map_add, map_one]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero h0 (by rwa [add_comm]))

/-- the reduction `R → F`, `y ↦ y₀` -/
def ev {y₀ : F} (h0 : y₀ ≠ 0) (h1 : 1 + y₀ ≠ 0) : Rloc K →+* F :=
  IsLocalization.Away.lift (X * (X + 1) : K[X]) (unit_at h0 h1)

variable {y₀ : F} (h0 : y₀ ≠ 0) (h1 : 1 + y₀ ≠ 0)

theorem ev_poly (f : K[X]) : ev h0 h1 (algebraMap K[X] (Rloc K) f) = Polynomial.aeval y₀ f :=
  IsLocalization.Away.lift_eq _ _ f

theorem ev_y : ev h0 h1 (y K) = y₀ := by
  rw [y, ev_poly, aeval_X]

theorem ev_algebraMap (c : K) : ev h0 h1 (algebraMap K (Rloc K) c) = algebraMap K F c := by
  rw [IsScalarTower.algebraMap_apply K K[X] (Rloc K), ev_poly, Polynomial.algebraMap_apply,
    aeval_C]
  rfl

theorem ev_w : ev h0 h1 (w K) = (1 + y₀)⁻¹ := by
  have := congrArg (ev h0 h1) (w_mul K)
  rw [map_mul, map_add, map_one, ev_y] at this
  exact eq_inv_of_mul_eq_one_left this

variable (ε : K)

/-- base change of `A(R)` along the reduction -/
def baseChange :
    Alg K ε →+* QuaternionAlgebra F (algebraMap K F ε) 0 (1 + y₀) where
  toFun x := ⟨ev h0 h1 x.re, ev h0 h1 x.imI, ev h0 h1 x.imJ, ev h0 h1 x.imK⟩
  map_one' := by ext <;> simp
  map_mul' x z := by
    ext <;> simp [ev_algebraMap, ev_y]
  map_zero' := by ext <;> simp
  map_add' x z := by ext <;> simp

end Reduction

/-! ## The splitting and the map `G(R) → PGL₂(F)` -/

section Split
variable {K : Type} [Field K] {F : Type} [Field F] [Algebra K F] {ε : K} {u α₀ : F}

/-- The split model `α ↦ diag(α₀, -α₀)`, `z ↦ splitZ u`, `αz ↦ diag(α₀, -α₀) splitZ u`. -/
def splitBasis (hu2 : u ^ 2 ≠ 1) (hα : α₀ ^ 2 = algebraMap K F ε) :
    QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) F) (algebraMap K F ε) 0
      (1 + specialize u) where
  i := splitDiag α₀ (-α₀)
  j := splitZ u
  k := splitDiag α₀ (-α₀) * splitZ u
  i_mul_i := by
    rw [zero_smul, add_zero, ← hα]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [splitDiag, Matrix.mul_apply, Fin.sum_univ_two, sq]
  j_mul_j := by
    rw [← sq, splitZ_sq hu2, specialize, one_div]
  i_mul_j := rfl
  j_mul_i := by
    rw [zero_smul, zero_sub]
    exact splitZ_anticomm u α₀

variable (hu : u ≠ 0) (hu2 : u ^ 2 ≠ 1) (hα : α₀ ^ 2 = algebraMap K F ε)

/-- the reduction `A(R) → M₂(F)` at `y₀ = (u² - 1)⁻¹` -/
def red : Alg K ε →+* Matrix (Fin 2) (Fin 2) F :=
  (splitBasis hu2 hα).liftHom.toRingHom.comp
    (baseChange (specialization u hu hu2).1 (specialization u hu hu2).2.1 ε)

/-- the reduction of the coefficients -/
abbrev evu : Rloc K →+* F := ev (K := K) (specialization u hu hu2).1 (specialization u hu hu2).2.1

theorem red_apply (x : Alg K ε) :
    red hu hu2 hα x = algebraMap F _ (evu hu hu2 x.re) + evu hu hu2 x.imI • splitDiag α₀ (-α₀) +
      evu hu hu2 x.imJ • splitZ u + evu hu hu2 x.imK • (splitDiag α₀ (-α₀) * splitZ u) :=
  rfl

theorem red_scalar (r : Rloc K) :
    red hu hu2 hα (algebraMap (Rloc K) (Alg K ε) r) = algebraMap F _ (evu hu hu2 r) := by
  rw [red_apply, QuaternionAlgebra.algebraMap_eq]
  simp

theorem red_K (c : K) :
    red hu hu2 hα (algebraMap (Rloc K) (Alg K ε) (algebraMap K (Rloc K) c)) =
      algebraMap K F c • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [red_scalar, ev_algebraMap, Algebra.algebraMap_eq_smul_one]

theorem red_b : red hu hu2 hα (bElt K ε) = 1 - splitZInv u := by
  have hs := specialization u hu hu2
  have hd := sub_ne_zero.mpr hu2
  rw [red_apply]
  simp only [bElt, map_one, map_neg, map_zero, zero_smul, add_zero, ev_w, hs.2.2.2]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [splitZ, splitZInv] <;> field_simp
  ring

theorem red_α : red hu hu2 hα (αElt : Alg K ε) = splitDiag α₀ (-α₀) := by
  rw [red_apply]
  simp [αElt]

theorem red_z : red hu hu2 hα (zElt K ε) = splitZ u := by
  rw [red_apply]
  simp [zElt]

theorem red_tor (c d : K) :
    red hu hu2 hα (⟨algebraMap K (Rloc K) c, algebraMap K (Rloc K) d, 0, 0⟩ : Alg K ε) =
      splitDiag (algebraMap K F c + algebraMap K F d * α₀)
        (algebraMap K F c - algebraMap K F d * α₀) := by
  rw [red_apply]
  simp only [ev_algebraMap, map_zero, zero_smul, add_zero]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [splitDiag, Algebra.algebraMap_eq_smul_one]
  ring

/-- the induced homomorphism `G(R) → PGL₂(F)` -/
def redG : Grp K ε →* PGL(2, F) :=
  QuotientGroup.lift (central K ε)
    (ProjGenLinGroup.mk.comp (Units.map (red hu hu2 hα).toMonoidHom)) (by
      rintro _ ⟨r, rfl⟩
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ProjGenLinGroup.mk_eq_one]
      refine Subgroup.mem_center_iff.mpr fun g => Units.ext ?_
      simp only [Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
      rw [red_scalar]
      exact (Algebra.commutes _ _).symm)

theorem redG_mk (a : (Alg K ε)ˣ) :
    redG hu hu2 hα (QuotientGroup.mk a) =
      ProjGenLinGroup.mk (Units.map (red hu hu2 hα).toMonoidHom a) := rfl

theorem red_inv (a : (Alg K ε)ˣ) :
    red hu hu2 hα ↑a⁻¹ = (red hu hu2 hα ↑a)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← map_mul, Units.mul_inv, map_one]

/-- A class in `PGL₂(F)` given by a nonzero multiple of a matrix of `SL₂(F)`. -/
theorem mk_eq_toPGL (g : GL (Fin 2) F) (A : SL(2, F)) (c : Fˣ)
    (h : (g : Matrix (Fin 2) (Fin 2) F) = (c : F) • (A : Matrix (Fin 2) (Fin 2) F)) :
    ProjGenLinGroup.mk g =
      ProjectiveSpecialLinearGroup.toPGL (QuotientGroup.mk' (Subgroup.center SL(2, F)) A) := by
  rw [QuotientGroup.mk'_apply, ProjectiveSpecialLinearGroup.toPGL_mk, eq_comm,
    ProjGenLinGroup.mk_eq_mk_iff]
  refine ⟨c, Units.ext ?_⟩
  rw [Units.val_mul, Matrix.SpecialLinearGroup.coe_GL_coe_matrix, GeneralLinearGroup.coe_scalar, h]
  ext k l
  fin_cases k <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem a_congr {r s : F} {hr : r ≠ 0} {hs : s ≠ 0} (h : r = s) : a u r hr = a u s hs := by
  subst h
  rfl

/-- The reduction of `t b t⁻¹` for the torus element `t = c + d α` with image `diag(t̄, t̄^p)`. -/
theorem redG_conj_b (p : ℕ) (hε : ¬ IsSquare ε) {c d : K} (hcd : (c, d) ≠ (0, 0)) {t : F}
    (ht : t ≠ 0) (h1 : algebraMap K F c + algebraMap K F d * α₀ = t)
    (h2 : algebraMap K F c - algebraMap K F d * α₀ = t ^ p) :
    redG hu hu2 hα (QuotientGroup.mk (torU hε c d hcd * bU K ε * (torU hε c d hcd)⁻¹)) =
      ProjectiveSpecialLinearGroup.toPGL (a u (t / t ^ p) (div_ne_zero ht (pow_ne_zero p ht))) := by
  rw [redG_mk]
  refine mk_eq_toPGL _ _ (Units.mk0 u⁻¹ (inv_ne_zero hu)) ?_
  have ht' : red hu hu2 hα ↑(torU hε c d hcd) = splitDiag t (t ^ p) := by
    rw [← h2, ← h1]
    exact red_tor hu hu2 hα c d
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Units.val_mul,
    map_mul, red_inv, ht', Units.val_mk0]
  rw [split_conj p hu ht, ← splitDiag_inv p ht]
  congr 2
  exact red_b hu hu2 hα

/-- The reduction of `t b' t⁻¹ = t α b t⁻¹`. -/
theorem redG_conj_αb (p : ℕ) (hε : ¬ IsSquare ε) {c d : K} (hcd : (c, d) ≠ (0, 0)) {t : F}
    (ht : t ≠ 0) (h1 : algebraMap K F c + algebraMap K F d * α₀ = t)
    (h2 : algebraMap K F c - algebraMap K F d * α₀ = t ^ p) {i : F} (hi : i ^ 2 = -1) :
    redG hu hu2 hα (QuotientGroup.mk (torU hε c d hcd * (αU (ne_zero_of_nonsquare hε) * bU K ε) *
      (torU hε c d hcd)⁻¹)) =
      ProjectiveSpecialLinearGroup.toPGL
        (C3.X22.h i hi * a u (t / t ^ p) (div_ne_zero ht (pow_ne_zero p ht))) := by
  have hα0 : α₀ ≠ 0 := by
    rintro rfl
    apply ne_zero_of_nonsquare hε
    apply (algebraMap K F).injective
    rw [← hα, map_zero]
    ring
  have hi0 : i ≠ 0 := fun e => by simp [e] at hi
  rw [redG_mk, C3.X22.h, a, ← map_mul]
  refine mk_eq_toPGL _ _ (Units.mk0 (α₀ / (i * u)) (div_ne_zero hα0 (mul_ne_zero hi0 hu))) ?_
  have ht' : red hu hu2 hα ↑(torU hε c d hcd) = splitDiag t (t ^ p) := by
    rw [← h2, ← h1]
    exact red_tor hu hu2 hα c d
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Units.val_mul,
    map_mul, red_inv, ht', Units.val_mk0]
  rw [split_conj_alpha p hu ht hi α₀, ← splitDiag_inv p ht]
  congr 2
  rw [← red_α hu hu2 hα, ← red_b hu hu2 hα]
  rfl

theorem red_entry (x : Alg K ε) :
    red hu hu2 hα x =
      !![evu hu hu2 x.re + evu hu hu2 x.imI * α₀,
          -(evu hu hu2 x.imJ + evu hu hu2 x.imK * α₀) * (u / (u ^ 2 - 1));
        -(evu hu hu2 x.imJ - evu hu hu2 x.imK * α₀) * u,
          evu hu hu2 x.re - evu hu hu2 x.imI * α₀] := by
  rw [red_apply]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [splitDiag, splitZ, Algebra.algebraMap_eq_smul_one] <;>
    ring

/-- **The kernel is the congruence kernel**: a class dies exactly when the three non-central
coordinates of a representative reduce to zero. -/
theorem redG_mk_eq_one (hα0 : α₀ ≠ 0) (h2 : (2 : F) ≠ 0) (x : (Alg K ε)ˣ) :
    redG hu hu2 hα (QuotientGroup.mk x) = 1 ↔
      evu hu hu2 (x : Alg K ε).imI = 0 ∧ evu hu hu2 (x : Alg K ε).imJ = 0 ∧
        evu hu hu2 (x : Alg K ε).imK = 0 := by
  rw [redG_mk, ProjGenLinGroup.mk_eq_one]
  constructor
  · intro hc
    rw [GeneralLinearGroup.center_eq_range_scalar] at hc
    obtain ⟨c, hc⟩ := hc
    have hM := congrArg (fun g : GL (Fin 2) F => (g : Matrix (Fin 2) (Fin 2) F)) hc
    simp only [GeneralLinearGroup.coe_scalar, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_coe, red_entry] at hM
    have e00 := congrFun (congrFun hM 0) 0
    have e01 := congrFun (congrFun hM 0) 1
    have e10 := congrFun (congrFun hM 1) 0
    have e11 := congrFun (congrFun hM 1) 1
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at e00 e11
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (by decide)] at e01 e10
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at e01 e10
    set I := evu hu hu2 (x : Alg K ε).imI
    set J := evu hu hu2 (x : Alg K ε).imJ
    set L := evu hu hu2 (x : Alg K ε).imK
    have hd := sub_ne_zero.mpr hu2
    have h1 : J + L * α₀ = 0 := by
      have : (J + L * α₀) * (u / (u ^ 2 - 1)) = 0 := by linear_combination e01
      exact (mul_eq_zero.mp this).resolve_right (div_ne_zero hu hd)
    have h3 : J - L * α₀ = 0 := by
      have : (J - L * α₀) * u = 0 := by linear_combination e10
      exact (mul_eq_zero.mp this).resolve_right hu
    have hJ : J = 0 := by
      have : 2 * J = 0 := by linear_combination h1 + h3
      exact (mul_eq_zero.mp this).resolve_left h2
    have hL : L = 0 := by
      have : (2 * α₀) * L = 0 := by linear_combination h1 - h3
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 hα0)
    have hI : I = 0 := by
      have : (2 * α₀) * I = 0 := by linear_combination e11 - e00
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 hα0)
    exact ⟨hI, hJ, hL⟩
  · rintro ⟨hI, hJ, hL⟩
    refine Subgroup.mem_center_iff.mpr fun g => Units.ext ?_
    simp only [Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    have e : red hu hu2 hα (x : Alg K ε) = algebraMap F _ (evu hu hu2 (x : Alg K ε).re) := by
      rw [red_apply, hI, hJ, hL]
      simp
    rw [e]
    exact (Algebra.commutes _ _).symm

end Split

/-! ## Finite fields: the coefficient field, the torus and `α₀` -/

section Finite
variable {p j : ℕ} {F : Type} [Field F] [Fintype F] {K : Type} [Field K] [Fintype K] [Algebra K F]

/-- The `p`-power map is a ring endomorphism. -/
theorem powHom (hp : IsPrimePow p) (hq : Fintype.card F = p ^ j) :
    ∃ f : F →+* F, ∀ x, f x = x ^ p := by
  obtain ⟨ℓ, k, hℓ, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hp
  rw [← pow_mul] at hq
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : CharP F ℓ := charP_of_card_eq_prime_pow hq
  exact ⟨iterateFrobenius F ℓ k, fun x => iterateFrobenius_def ℓ k x⟩

/-- The `p`-fixed elements form a subfield with exactly `p` elements. -/
theorem fixed_subfield (hp : IsPrimePow p) (hj : 0 < j) (hq : Fintype.card F = p ^ j) :
    ∃ S : Subfield F, (∀ x : F, x ∈ S ↔ x ^ p = x) ∧ Nat.card S = p := by
  obtain ⟨ℓ, k, hℓ, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hp
  rw [← pow_mul] at hq
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : CharP F ℓ := charP_of_card_eq_prime_pow hq
  let S := (iterateFrobenius F ℓ k).eqLocusField (RingHom.id F)
  have hmem : ∀ x : F, x ∈ S ↔ x ^ ℓ ^ k = x := fun x => by
    simp [S, iterateFrobenius_def]
  refine ⟨S, hmem, ?_⟩
  have hq1 : 1 < ℓ ^ k := Nat.one_lt_pow hk.ne' hℓ.one_lt
  have hP0 : (X ^ ℓ ^ k - X : F[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hq1
  have hroot : ∀ x : F, x ∈ (X ^ ℓ ^ k - X : F[X]).rootSet F ↔ x ∈ S := fun x => by
    rw [mem_rootSet_of_ne hP0, hmem]
    simp [sub_eq_zero]
  have hsep : (X ^ ℓ ^ k - X : F[X]).Separable :=
    galois_poly_separable ℓ (ℓ ^ k) (dvd_pow_self ℓ hk.ne')
  have hsplit : Splits ((X ^ ℓ ^ k - X : F[X]).map (algebraMap F F)) := by
    rw [Algebra.algebraMap_self, Polynomial.map_id]
    have hall : Splits (X ^ Nat.card F - X : F[X]) := Polynomial.splits_X_pow_nat_card_sub_X
    rw [Nat.card_eq_fintype_card, hq, pow_mul] at hall
    refine hall.of_dvd ?_ ?_
    · exact FiniteField.X_pow_card_sub_X_ne_zero F (Nat.one_lt_pow hj.ne' hq1)
    · simpa using dvd_pow_pow_sub_self_of_dvd (r := (X : F[X])) (p := ℓ ^ k) (one_dvd j)
  have hcard := card_rootSet_eq_natDegree hsep hsplit
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq F hq1] at hcard
  calc Nat.card S = Nat.card ((X ^ ℓ ^ k - X : F[X]).rootSet F) :=
        Nat.card_congr (Equiv.subtypeEquivRight (fun x => (hroot x).symm))
    _ = Fintype.card ((X ^ ℓ ^ k - X : F[X]).rootSet F) := Nat.card_eq_fintype_card
    _ = ℓ ^ k := hcard

omit [Fintype F] in
theorem alg_fixed (hK : Fintype.card K = p) (c : K) :
    (algebraMap K F c) ^ p = algebraMap K F c := by
  rw [← map_pow, ← hK, FiniteField.pow_card]

/-- Every `p`-fixed element of `F` comes from `K`. -/
theorem mem_range_of_fixed (hp : IsPrimePow p) (hj : 0 < j) (hq : Fintype.card F = p ^ j)
    (hK : Fintype.card K = p) {x : F} (hx : x ^ p = x) : ∃ c : K, algebraMap K F c = x := by
  obtain ⟨S, hS, hc⟩ := fixed_subfield hp hj hq
  let g : K → S := fun c => ⟨algebraMap K F c, (hS _).mpr (alg_fixed hK c)⟩
  have hg : Function.Injective g := fun a b e =>
    (algebraMap K F).injective (congrArg Subtype.val e)
  have hcard : Nat.card S ≤ Nat.card K := by rw [hc, Nat.card_eq_fintype_card, hK]
  obtain ⟨c, e⟩ := (hg.bijective_of_nat_card_le hcard).2 ⟨x, (hS x).mpr hx⟩
  exact ⟨c, congrArg Subtype.val e⟩

theorem ringChar_ne_two_of_odd {L : Type} [Field L] [Fintype L] {n : ℕ}
    (hn : Fintype.card L = n) (ho : Odd n) : ringChar L ≠ 2 := by
  intro e
  have := FiniteField.even_card_of_char_two e
  rw [hn] at this
  exact Nat.not_even_iff_odd.mpr ho (Nat.even_iff.mpr this)

/-- A square root `α₀` of a nonsquare `ε` of `K`, negated by the `p`-power map. -/
theorem exists_alpha (hp : IsPrimePow p) (ho : Odd p) (hj : 0 < j) (he : Even j)
    (hq : Fintype.card F = p ^ j) (hK : Fintype.card K = p) {ε : K} (hε : ¬ IsSquare ε) :
    ∃ α₀ : F, α₀ ^ 2 = algebraMap K F ε ∧ α₀ ^ p = -α₀ := by
  have hK2 : ringChar K ≠ 2 := ringChar_ne_two_of_odd hK ho
  obtain ⟨α₀, hα⟩ := C3.Tanner.square_even hK2 he (by rw [hq, hK]) ε
  have hα2 : α₀ ^ 2 = algebraMap K F ε := by rw [hα, sq]
  refine ⟨α₀, hα2, ?_⟩
  have h1 : (α₀ ^ p) ^ 2 = α₀ ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, hα2, alg_fixed hK]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h
  · exfalso
    obtain ⟨s, hs⟩ := mem_range_of_fixed hp hj hq hK h
    apply hε
    refine ⟨s, (algebraMap K F).injective ?_⟩
    rw [map_mul, hs, ← sq, hα2]
  · exact h

variable {α₀ : F}

theorem torus_frob (hp : IsPrimePow p) (hq : Fintype.card F = p ^ j) (hK : Fintype.card K = p)
    (hαp : α₀ ^ p = -α₀) (c d : K) :
    (algebraMap K F c + algebraMap K F d * α₀) ^ p = algebraMap K F c - algebraMap K F d * α₀ := by
  obtain ⟨f, hf⟩ := powHom hp hq
  rw [← hf, map_add, map_mul, hf, hf, hf, alg_fixed hK, alg_fixed hK, hαp]
  ring

theorem torus_fixed (hp : IsPrimePow p) (hq : Fintype.card F = p ^ j) (hK : Fintype.card K = p)
    (hαp : α₀ ^ p = -α₀) (c d : K) :
    (algebraMap K F c + algebraMap K F d * α₀) ^ (p ^ 2) =
      algebraMap K F c + algebraMap K F d * α₀ := by
  obtain ⟨f, hf⟩ := powHom hp hq
  rw [sq, pow_mul, torus_frob hp hq hK hαp, ← hf, map_sub, map_mul, hf, hf, hf, alg_fixed hK,
    alg_fixed hK, hαp]
  ring

theorem torus_ne_zero (hp : IsPrimePow p) (hq : Fintype.card F = p ^ j) (hK : Fintype.card K = p)
    (hαp : α₀ ^ p = -α₀) (hα0 : α₀ ≠ 0) (h2 : (2 : F) ≠ 0) {c d : K} (hcd : (c, d) ≠ (0, 0)) :
    algebraMap K F c + algebraMap K F d * α₀ ≠ 0 := by
  intro e
  have e2 : algebraMap K F c - algebraMap K F d * α₀ = 0 := by
    rw [← torus_frob hp hq hK hαp, e, zero_pow hp.ne_zero]
  have hc : algebraMap K F c = 0 := by
    have : (2 : F) * algebraMap K F c = 0 := by linear_combination e + e2
    exact (mul_eq_zero.mp this).resolve_left h2
  have hd : algebraMap K F d = 0 := by
    have : (2 * α₀) * algebraMap K F d = 0 := by linear_combination e - e2
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 hα0)
  apply hcd
  rw [(map_eq_zero _).mp hc, (map_eq_zero _).mp hd]

/-- Every solution of `t^(p²) = t` is `c + d α₀` with `c, d ∈ K`. -/
theorem torus_param (hp : IsPrimePow p) (hj : 0 < j) (hq : Fintype.card F = p ^ j)
    (hK : Fintype.card K = p) (hαp : α₀ ^ p = -α₀) (hα0 : α₀ ≠ 0) (h2 : (2 : F) ≠ 0) {t : F}
    (ht : t ^ (p ^ 2) = t) : ∃ c d : K, algebraMap K F c + algebraMap K F d * α₀ = t := by
  obtain ⟨f, hf⟩ := powHom hp hq
  have hft : f (f t) = t := by rw [hf, hf, ← pow_mul, ← sq, ht]
  have hfα : f α₀ = -α₀ := by rw [hf, hαp]
  have hf2 : f 2 = 2 := map_ofNat f 2
  obtain ⟨c, hc⟩ := mem_range_of_fixed hp hj hq hK (x := (t + f t) / 2) (by
    rw [← hf, map_div₀, map_add, hft, hf2, add_comm])
  obtain ⟨d, hd⟩ := mem_range_of_fixed hp hj hq hK (x := (t - f t) / (2 * α₀)) (by
    rw [← hf, map_div₀, map_sub, map_mul, hft, hf2, hfα]
    field_simp
    ring)
  refine ⟨c, d, ?_⟩
  rw [hc, hd]
  field_simp
  ring

end Finite


/-! ## The odd-index obstruction for the cited elements -/

section Obstruction
variable {K : Type} [Field K] {ε : K}

theorem αElt_mul_self :
    (αElt * αElt : Alg K ε) = algebraMap (Rloc K) (Alg K ε) (algebraMap K (Rloc K) ε) := by
  rw [QuaternionAlgebra.algebraMap_eq]
  ext <;> simp [αElt]

theorem zElt_mul_αElt : zElt K ε * αElt = -(αElt * zElt K ε) := by
  ext <;> simp [zElt, αElt]

theorem zElt_mul_inv : zElt K ε * ⟨0, 0, w K, 0⟩ = 1 := by
  have h := w_mul K
  ext
  · simp [zElt]
    linear_combination h
  all_goals simp [zElt]

variable {L : Type} [Fintype K] [Field L] [Fintype L] [Algebra K L]

/-- **The odd-index obstruction for the cited generators.**  Let `|K| ≡ 1 (mod 4)`, let `L` have
`|K|^j` elements with `j` odd, and let `ψ : A(R) → M₂(L)` be any ring homomorphism that restricts to
`K → L` on the constants.  Then no conjugate of the image of `b` lies in `PSL₂(L)` together with a
conjugate of the image of `b' = α b`. -/
theorem cited_odd_obstruction (hq : Fintype.card K % 4 = 1) {j : ℕ} (hj : Odd j)
    (hL : Fintype.card L = Fintype.card K ^ j) (hε : ¬ IsSquare ε)
    (ψ : Alg K ε →+* Matrix (Fin 2) (Fin 2) L)
    (hψ : ∀ c : K, ψ (algebraMap (Rloc K) (Alg K ε) (algebraMap K (Rloc K) c)) =
      algebraMap K L c • (1 : Matrix (Fin 2) (Fin 2) L))
    (s t : (Alg K ε)ˣ) :
    ¬ (C3.Tanner.InPSL (ψ ↑(s * bU K ε * s⁻¹)) ∧
      C3.Tanner.InPSL (ψ ↑(t * (αU (ne_zero_of_nonsquare hε) * bU K ε) * t⁻¹))) := by
  have hinv : ∀ x : (Alg K ε)ˣ, ψ ↑x⁻¹ = (ψ ↑x)⁻¹ := fun x =>
    (Matrix.inv_eq_right_inv (by rw [← map_mul, Units.mul_inv, map_one])).symm
  have hdet : ∀ x : (Alg K ε)ˣ, IsUnit (ψ ↑x).det := fun x =>
    Matrix.isUnit_det_of_right_inverse (by rw [← map_mul, Units.mul_inv, map_one])
  have hA : ψ αElt * ψ αElt = algebraMap K L ε • (1 : Matrix (Fin 2) (Fin 2) L) := by
    rw [← map_mul, αElt_mul_self, hψ]
  have hAZ : ψ (zElt K ε) * ψ αElt = -(ψ αElt * ψ (zElt K ε)) := by
    rw [← map_mul, ← map_mul, ← map_neg, zElt_mul_αElt]
  have hZ : IsUnit (ψ (zElt K ε)).det :=
    Matrix.isUnit_det_of_right_inverse (B := ψ ⟨0, 0, w K, 0⟩)
      (by rw [← map_mul, zElt_mul_inv, map_one])
  have e1 : ψ ↑(s * bU K ε * s⁻¹) = ψ ↑s * ψ (bElt K ε) * (ψ ↑s)⁻¹ := by
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, hinv]
    rfl
  have e2 : ψ ↑(t * (αU (ne_zero_of_nonsquare hε) * bU K ε) * t⁻¹) =
      ψ ↑t * (ψ αElt * ψ (bElt K ε)) * (ψ ↑t)⁻¹ := by
    rw [Units.val_mul, Units.val_mul, Units.val_mul, map_mul, map_mul, map_mul, hinv]
    rfl
  rw [e1, e2]
  exact C3.Tanner.odd_index_obstruction hq hj hL hε hA hAZ hZ _ _ (hdet s) (hdet t)

end Obstruction


/-! ## The class of `z`: a caveat to the cited Claim 6.6(iv)–(v) -/

section Caveat
variable {K : Type} [Field K] {F : Type} [Field F] [Algebra K F] {ε : K} {u α₀ : F}

theorem zInv_mul_zElt : (⟨0, 0, w K, 0⟩ : Alg K ε) * zElt K ε = 1 := by
  have h := w_mul K
  ext
  · simp [zElt]
    linear_combination h
  all_goals simp [zElt]

/-- `z` as a unit, with inverse `(1+y)⁻¹ z` -/
def zU : (Alg K ε)ˣ := ⟨zElt K ε, ⟨0, 0, w K, 0⟩, zElt_mul_inv, zInv_mul_zElt⟩

theorem splitZ_det (hu2 : u ^ 2 ≠ 1) :
    (splitZ u).det = -(u ^ 2 - 1) * (u / (u ^ 2 - 1)) ^ 2 := by
  have hd := sub_ne_zero.mpr hu2
  simp only [splitZ, Matrix.det_fin_two_of]
  field_simp
  ring

/-- **The class of `z` and `PSL₂`.**  The reduction of the class of `z` lies in the image of
`PSL₂(F)` exactly when `-(u² - 1)` is a square of `F`.  So the congruence map `G(R) → PGL₂(F)` need
not land in `PSL₂(F)`, while the images of `A` and `B` always do (`Data.identify`). -/
theorem redG_z_mem_PSL_iff (hu : u ≠ 0) (hu2 : u ^ 2 ≠ 1) (hα : α₀ ^ 2 = algebraMap K F ε) :
    redG hu hu2 hα (QuotientGroup.mk (zU (K := K) (ε := ε))) ∈
        (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := F)).range ↔
      IsSquare (-(u ^ 2 - 1)) := by
  have hd := sub_ne_zero.mpr hu2
  have hq : u / (u ^ 2 - 1) ≠ 0 := div_ne_zero hu hd
  have hz : ((Units.map (red hu hu2 hα).toMonoidHom (zU (K := K) (ε := ε)) : GL (Fin 2) F) :
      Matrix (Fin 2) (Fin 2) F) = splitZ u := red_z hu hu2 hα
  rw [redG_mk]
  constructor
  · rintro ⟨x, hx⟩
    induction x using QuotientGroup.induction_on with
    | H S =>
      rw [ProjectiveSpecialLinearGroup.toPGL_mk, ProjGenLinGroup.mk_eq_mk_iff] at hx
      obtain ⟨c, hc⟩ := hx
      have hM := congrArg (fun g : GL (Fin 2) F => (g : Matrix (Fin 2) (Fin 2) F)) hc
      simp only [Units.val_mul, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
        GeneralLinearGroup.coe_scalar] at hM
      rw [hz] at hM
      have hdet := congrArg Matrix.det hM
      rw [Matrix.det_mul, S.2, one_mul, Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two,
        splitZ_det hu2] at hdet
      refine ⟨(c : F) / (u / (u ^ 2 - 1)), ?_⟩
      calc -(u ^ 2 - 1) = -(u ^ 2 - 1) * (u / (u ^ 2 - 1)) ^ 2 / (u / (u ^ 2 - 1)) ^ 2 :=
            (mul_div_cancel_right₀ _ (pow_ne_zero 2 hq)).symm
        _ = (c : F) * c / (u / (u ^ 2 - 1)) ^ 2 := by rw [← hdet]
        _ = (c : F) / (u / (u ^ 2 - 1)) * ((c : F) / (u / (u ^ 2 - 1))) := by ring
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hd (by linear_combination -hc)
    have hdet1 : (((c * (u / (u ^ 2 - 1)))⁻¹ • splitZ u : Matrix (Fin 2) (Fin 2) F)).det = 1 := by
      rw [Matrix.det_smul, Fintype.card_fin, splitZ_det hu2, hc]
      field_simp
    let S : SL(2, F) := ⟨_, hdet1⟩
    refine ⟨QuotientGroup.mk' _ S, (mk_eq_toPGL _ S
      (Units.mk0 (c * (u / (u ^ 2 - 1))) (mul_ne_zero hc0 hq)) ?_).symm⟩
    rw [hz, Units.val_mk0]
    change splitZ u = (c * (u / (u ^ 2 - 1))) • ((c * (u / (u ^ 2 - 1)))⁻¹ • splitZ u)
    rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero hc0 hq), one_smul]

end Caveat

end
end C3.X22.Cited

/-! ## Identification for the data of a member -/

namespace C3.X22.Data
open C3.X22.Cited Polynomial Matrix
open scoped MatrixGroups
noncomputable section
variable {p j : ℕ} (d : Data p j)

theorem F_two_ne_zero (ho : Odd p) : (2 : d.F) ≠ 0 :=
  Ring.two_ne_zero (ringChar_ne_two_of_odd d.card ho.pow)

variable {K : Type} [Field K] [Fintype K] [Algebra K d.F] {ε : K}

/-- **Identification of `A`.**  The reduction of `A = {t b t⁻¹}` is the image of the named family. -/
theorem image_A (hp : IsPrimePow p) (ho : Odd p) (hj : 2 < j) (he : Even j)
    (hK : Fintype.card K = p) (hε : ¬ IsSquare ε) {α₀ : d.F} (hα : α₀ ^ 2 = algebraMap K d.F ε)
    (hαp : α₀ ^ p = -α₀) :
    redG d.nz d.proper hα '' citedA hε =
      ProjectiveSpecialLinearGroup.toPGL '' Set.range d.family := by
  have hα0 : α₀ ≠ 0 := by
    rintro rfl
    apply ne_zero_of_nonsquare hε
    apply (algebraMap K d.F).injective
    rw [← hα, map_zero]
    ring
  have h2 := d.F_two_ne_zero ho
  have h3 := odd_three hp ho
  ext g
  constructor
  · rintro ⟨x, ⟨c, e, hce, rfl⟩, rfl⟩
    have ht0 := torus_ne_zero hp d.card hK hαp hα0 h2 hce
    rw [redG_conj_b d.nz d.proper hα p hε hce ht0 rfl (torus_frob hp d.card hK hαp c e).symm]
    obtain ⟨k, hk⟩ := (d.labels_exact h3 hj he _).mpr
      ⟨_, ht0, torus_fixed hp d.card hK hαp c e, rfl⟩
    exact ⟨d.family k, ⟨k, rfl⟩, congrArg _ (a_congr hk)⟩
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    obtain ⟨t, ht0, htf, htk⟩ := (d.labels_exact h3 hj he _).mp ⟨k, rfl⟩
    obtain ⟨c, e, hce⟩ := torus_param hp (by omega) d.card hK hαp hα0 h2 htf
    have hcd : (c, e) ≠ (0, 0) := by
      rintro he0
      simp only [Prod.mk.injEq] at he0
      rw [he0.1, he0.2] at hce
      simp at hce
      exact ht0 hce.symm
    have htp : algebraMap K d.F c - algebraMap K d.F e * α₀ = t ^ p := by
      rw [← hce]
      exact (torus_frob hp d.card hK hαp c e).symm
    refine ⟨_, ⟨c, e, hcd, rfl⟩, ?_⟩
    rw [redG_conj_b d.nz d.proper hα p hε hcd ht0 hce htp]
    exact congrArg _ (a_congr htk)

/-- **Identification of `B`.**  The reduction of `B = {t b' t⁻¹}` is the image of the named
family `d.inverter * d.family`. -/
theorem image_B (hp : IsPrimePow p) (ho : Odd p) (hj : 2 < j) (he : Even j)
    (hK : Fintype.card K = p) (hε : ¬ IsSquare ε) {α₀ : d.F} (hα : α₀ ^ 2 = algebraMap K d.F ε)
    (hαp : α₀ ^ p = -α₀) :
    redG d.nz d.proper hα '' citedB hε =
      ProjectiveSpecialLinearGroup.toPGL '' Set.range (fun k => d.inverter * d.family k) := by
  have hα0 : α₀ ≠ 0 := by
    rintro rfl
    apply ne_zero_of_nonsquare hε
    apply (algebraMap K d.F).injective
    rw [← hα, map_zero]
    ring
  have h2 := d.F_two_ne_zero ho
  have h3 := odd_three hp ho
  ext g
  constructor
  · rintro ⟨x, ⟨c, e, hce, rfl⟩, rfl⟩
    have ht0 := torus_ne_zero hp d.card hK hαp hα0 h2 hce
    rw [redG_conj_αb d.nz d.proper hα p hε hce ht0 rfl (torus_frob hp d.card hK hαp c e).symm
      d.root]
    obtain ⟨k, hk⟩ := (d.labels_exact h3 hj he _).mpr
      ⟨_, ht0, torus_fixed hp d.card hK hαp c e, rfl⟩
    exact ⟨_, ⟨k, rfl⟩, congrArg _ (congrArg _ (a_congr hk))⟩
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    obtain ⟨t, ht0, htf, htk⟩ := (d.labels_exact h3 hj he _).mp ⟨k, rfl⟩
    obtain ⟨c, e, hce⟩ := torus_param hp (by omega) d.card hK hαp hα0 h2 htf
    have hcd : (c, e) ≠ (0, 0) := by
      rintro he0
      simp only [Prod.mk.injEq] at he0
      rw [he0.1, he0.2] at hce
      simp at hce
      exact ht0 hce.symm
    have htp : algebraMap K d.F c - algebraMap K d.F e * α₀ = t ^ p := by
      rw [← hce]
      exact (torus_frob hp d.card hK hαp c e).symm
    refine ⟨_, ⟨c, e, hcd, rfl⟩, ?_⟩
    rw [redG_conj_αb d.nz d.proper hα p hε hcd ht0 hce htp d.root]
    exact congrArg _ (congrArg _ (a_congr htk))


/-- The reduction map of coefficients is onto: the residue field of the prime of `y₀` is `F`. -/
theorem ev_surjective (hp : IsPrimePow p) (hK : Fintype.card K = p) :
    Function.Surjective (evu (K := K) d.nz d.proper) := by
  obtain ⟨e, he⟩ := full_residue K hK d.card (specialize d.u)
    (specialization_full d.card hp d.u d.full)
  intro x
  obtain ⟨f, hf⟩ := AdjoinRoot.mk_surjective (e.symm x)
  refine ⟨algebraMap K[X] (Rloc K) f, ?_⟩
  rw [ev_poly, ← he, Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq, hf,
    AlgEquiv.apply_symm_apply]

theorem orderOf_inverter_family (ho : Odd p) (k : Fin (p + 1)) :
    orderOf (d.inverter * d.family k) = 2 := by
  apply orderOf_eq_prime
  · rw [sq, ← mul_assoc, d.action, inv_mul_cancel]
  · intro he
    have eq : d.family k = d.inverter := mul_left_cancel (he.trans d.square.symm)
    have := d.orders ho k
    rw [eq] at this
    exact this.not_ge (orderOf_le_of_pow_eq_one zero_lt_two (by rw [sq, d.square]))

/-- **Identification with the cited construction.**  For every field `K ⊆ F` with `p` elements and
every nonsquare `ε` of `K` there is `α₀` with `α₀² = ε` such that the congruence map
`G(R) → PGL₂(F)` at `y₀ = (u² - 1)⁻¹` sends `A` and `B` onto the images of the named families of
`PSL₂(F)`, and `Γ = ⟨A⟩`, `Γ' = ⟨B⟩` onto the images of the subgroups they generate.  The kernel is the
congruence kernel, the residue map is onto `F`, and the element orders are those of the manuscript. -/
theorem identify (hp : IsPrimePow p) (ho : Odd p) (hj : 2 < j) (he : Even j)
    (hK : Fintype.card K = p) (hε : ¬ IsSquare ε) :
    ∃ (α₀ : d.F) (hα : α₀ ^ 2 = algebraMap K d.F ε),
      redG d.nz d.proper hα '' citedA hε =
        ProjectiveSpecialLinearGroup.toPGL '' Set.range d.family ∧
      redG d.nz d.proper hα '' citedB hε =
        ProjectiveSpecialLinearGroup.toPGL '' Set.range (fun k => d.inverter * d.family k) ∧
      (Subgroup.closure (citedA hε)).map (redG d.nz d.proper hα) =
        (Subgroup.closure (Set.range d.family)).map ProjectiveSpecialLinearGroup.toPGL ∧
      (Subgroup.closure (citedB hε)).map (redG d.nz d.proper hα) =
        (Subgroup.closure (Set.range (fun k => d.inverter * d.family k))).map
          ProjectiveSpecialLinearGroup.toPGL ∧
      (∀ x : (Alg K ε)ˣ, redG d.nz d.proper hα (QuotientGroup.mk x) = 1 ↔
        evu d.nz d.proper (x : Alg K ε).imI = 0 ∧ evu d.nz d.proper (x : Alg K ε).imJ = 0 ∧
          evu d.nz d.proper (x : Alg K ε).imK = 0) ∧
      Function.Surjective (evu (K := K) d.nz d.proper) ∧
      (∀ g ∈ redG d.nz d.proper hα '' citedA hε, 2 < orderOf g) ∧
      (∀ g ∈ redG d.nz d.proper hα '' citedB hε, orderOf g = 2) := by
  obtain ⟨α₀, hα, hαp⟩ := exists_alpha hp ho (by omega) he d.card hK hε
  have hα0 : α₀ ≠ 0 := by
    rintro rfl
    apply ne_zero_of_nonsquare hε
    apply (algebraMap K d.F).injective
    rw [← hα, map_zero]
    ring
  have hA := d.image_A hp ho hj he hK hε hα hαp
  have hB := d.image_B hp ho hj he hK hε hα hαp
  refine ⟨α₀, hα, hA, hB, ?_, ?_, fun x => redG_mk_eq_one d.nz d.proper hα hα0 (d.F_two_ne_zero ho) x,
    d.ev_surjective hp hK, ?_, ?_⟩
  · rw [MonoidHom.map_closure, MonoidHom.map_closure, hA]
  · rw [MonoidHom.map_closure, MonoidHom.map_closure, hB]
  · rw [hA]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [orderOf_injective _ ProjectiveSpecialLinearGroup.toPGL_injective]
    exact d.orders ho k
  · rw [hB]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [orderOf_injective _ ProjectiveSpecialLinearGroup.toPGL_injective]
    exact d.orderOf_inverter_family ho k


/-- A coefficient field: the `p`-fixed subfield of `F`, which has `p` elements and a nonsquare. -/
theorem exists_coefficients (hp : IsPrimePow p) (ho : Odd p) (hj : 0 < j) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra K d.F),
      Fintype.card K = p ∧ ∃ ε : K, ¬ IsSquare ε := by
  obtain ⟨S, -, hc⟩ := fixed_subfield hp hj d.card
  let : Fintype S := Fintype.ofFinite S
  have hcard : Fintype.card S = p := by rw [← Nat.card_eq_fintype_card, hc]
  obtain ⟨ε, hε⟩ := FiniteField.exists_nonsquare (ringChar_ne_two_of_odd hcard ho)
  exact ⟨S, inferInstance, inferInstance, inferInstance, hcard, ε, hε⟩

end
end C3.X22.Data

namespace C3.X22
open C3.X22.Cited
open scoped MatrixGroups

/-- **Identification for every odd prime power `p` and every even `j > 2`.**  The data exist, and
for each of them some field of `p` elements, nonsquare `ε` and square root `α₀` make the reduction
of the cited sets `A` and `B` equal to the images of the named families in `PGL₂(F)`. -/
theorem identification (p : ℕ) (hp : IsPrimePow p) (ho : Odd p) (j : ℕ) (hj : 2 < j)
    (he : Even j) :
    Nonempty (Data p j) ∧ ∀ d : Data p j,
      ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra K d.F) (ε : K)
        (hε : ¬ IsSquare ε) (α₀ : d.F) (hα : α₀ ^ 2 = algebraMap K d.F ε),
        Fintype.card K = p ∧
        redG d.nz d.proper hα '' citedA hε =
          Matrix.ProjectiveSpecialLinearGroup.toPGL '' Set.range d.family ∧
        redG d.nz d.proper hα '' citedB hε =
          Matrix.ProjectiveSpecialLinearGroup.toPGL ''
            Set.range (fun k => d.inverter * d.family k) := by
  refine ⟨construct hp ho hj he, fun d => ?_⟩
  obtain ⟨K, _, _, _, hK, ε, hε⟩ := d.exists_coefficients hp ho (by omega)
  obtain ⟨α₀, hα, hA, hB, -⟩ := d.identify hp ho hj he hK hε
  exact ⟨K, inferInstance, inferInstance, inferInstance, ε, hε, α₀, hα, hK, hA, hB⟩

end C3.X22
