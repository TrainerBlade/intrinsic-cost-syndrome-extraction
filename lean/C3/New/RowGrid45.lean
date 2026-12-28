import C3.New.GridRow
/-!
# The hypergraph product code `[[45,9]]` on the grid with attached qubits

Data of `evidence/finite-evidence/circuits/published-circuit-study/results/hgp45-grid/`:

* `definition.json`, SHA-256
  `24ede65fe1225ffbed8fbab9e0b4d8fce19b22448c4588ff0289aaac607e61bd`
* `physical-schedule.json`, SHA-256
  `10854ce6fcdc7ce045004827b560d8eb0c9dc0813808c87a0c910e7fd70f579e`

The circuit consists of 18 groups of eight layers and four layers for the check qubits.  Its parity
measurements have one register for each outcome, `regs` are the registers with the outcomes of the
checks, and the conditioned Pauli gates contain the lists of registers whose parity is the condition.
The numbering of the sites is `gridEnc 6`.
-/

namespace C3.Grid45

/-- The `X` checks. -/
def hx : List ℕ :=
  [0x1001001001, 0x2002002002, 0x3004004004, 0x4008008008, 0x5010010010, 0x6020020020,
    0x8040001040, 0x10080002080, 0x18100004100, 0x20200008200, 0x28400010400, 0x30800020800,
    0x40041040000, 0x80082080000, 0xc0104100000, 0x100208200000, 0x140410400000, 0x180820800000,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The `Z` checks. -/
def hz : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x1000000015, 0x2000000026, 0x4000000038,
    0x8000000540, 0x10000000980, 0x20000000e00, 0x9000015000, 0x12000026000, 0x24000038000,
    0x40000540000, 0x80000980000, 0x100000e00000, 0x41015000000, 0x82026000000, 0x104038000000,
    0x48540000000, 0x90980000000, 0x120e00000000]

/-- The products of `X` that commute with the checks. -/
def gx : List ℕ :=
  [0x1018018001, 0x2028028002, 0x3030030004, 0x4008008008, 0x5010010010, 0x6020020020,
    0x8600018040, 0x10a00028080, 0x18c00030100, 0x20200008200, 0x28400010400, 0x30800020800,
    0x19000, 0x2a000, 0x34000, 0x40618040000, 0x80a28080000, 0xc0c30100000, 0x100208200000,
    0x140410400000, 0x180820800000, 0x19000000, 0x2a000000, 0x34000000, 0x640000000, 0xa80000000,
    0xd00000000]

/-- The products of `Z` that commute with the checks. -/
def gz : List ℕ :=
  [0x1014500001, 0x2024900002, 0x4100004, 0x4030c00008, 0x10400010, 0x20800020, 0x8500500040,
    0x10900900080, 0x100100100, 0x20c00c00200, 0x400400400, 0x800800800, 0x9514001000,
    0x12924002000, 0x104004000, 0x24c30008000, 0x410010000, 0x820020000, 0x40000540000,
    0x80000980000, 0x100000e00000, 0x41015000000, 0x82026000000, 0x104038000000, 0x48540000000,
    0x90980000000, 0x120e00000000]

/-- The registers of the outcomes of the checks. -/
def regs : List ℕ :=
  [612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626, 627, 628, 629, 1242,
    1243, 1244, 1245, 1246, 1247, 1248, 1249, 1250, 1251, 1252, 1253, 1254, 1255, 1256, 1257,
    1258, 1259]

/-- Layers 0 to 19 of the circuit. -/
def prog0 : List (List Gate) :=
  [[.prep true 45, .prep true 46, .prep true 47, .prep true 48, .prep true 49, .prep true 50,
     .prep true 51, .prep true 52, .prep true 53, .prep true 54, .prep true 55, .prep true 56,
     .prep true 57, .prep true 58, .prep true 59, .prep true 60, .prep true 61, .prep true 62],
   [.prep true 81, .prep true 90, .prep true 99, .prep true 108, .prep true 117, .prep true 126,
     .prep true 135, .prep true 144, .prep true 153, .prep true 82, .prep true 91, .prep true
     100, .prep true 109, .prep true 118, .prep true 127, .prep true 136, .prep true 145, .prep
     true 154, .prep true 83, .prep true 92, .prep true 101, .prep true 110, .prep true 119,
     .prep true 128, .prep true 137, .prep true 146, .prep true 155, .prep true 84, .prep true
     93, .prep true 102, .prep true 111, .prep true 120, .prep true 129, .prep true 138, .prep
     true 147, .prep true 156, .prep true 85, .prep true 94, .prep true 103, .prep true 112,
     .prep true 121, .prep true 130, .prep true 139, .prep true 148, .prep true 157, .prep true
     86, .prep true 95, .prep true 104, .prep true 113, .prep true 122, .prep true 131, .prep
     true 140, .prep true 149, .prep true 158],
   [.m2 false 81 90 0, .m2 false 99 108 1, .m2 false 117 126 2, .m2 false 135 144 3, .m2 false
     82 91 17, .m2 false 100 109 18, .m2 false 118 127 19, .m2 false 136 145 20, .m2 false 83 92
     34, .m2 false 101 110 35, .m2 false 119 128 36, .m2 false 137 146 37, .m2 false 84 93 51,
     .m2 false 102 111 52, .m2 false 120 129 53, .m2 false 138 147 54, .m2 false 85 94 68, .m2
     false 103 112 69, .m2 false 121 130 70, .m2 false 139 148 71, .m2 false 86 95 85, .m2 false
     104 113 86, .m2 false 122 131 87, .m2 false 140 149 88],
   [.fix true 90 [0], .fix true 108 [1], .fix true 126 [2], .fix true 144 [3], .fix true 91
     [17], .fix true 109 [18], .fix true 127 [19], .fix true 145 [20], .fix true 92 [34], .fix
     true 110 [35], .fix true 128 [36], .fix true 146 [37], .fix true 93 [51], .fix true 111
     [52], .fix true 129 [53], .fix true 147 [54], .fix true 94 [68], .fix true 112 [69], .fix
     true 130 [70], .fix true 148 [71], .fix true 95 [85], .fix true 113 [86], .fix true 131
     [87], .fix true 149 [88]],
   [.m2 false 90 99 4, .m2 false 108 117 5, .m2 false 126 135 6, .m2 false 144 153 7, .m2 false
     91 100 21, .m2 false 109 118 22, .m2 false 127 136 23, .m2 false 145 154 24, .m2 false 92
     101 38, .m2 false 110 119 39, .m2 false 128 137 40, .m2 false 146 155 41, .m2 false 93 102
     55, .m2 false 111 120 56, .m2 false 129 138 57, .m2 false 147 156 58, .m2 false 94 103 72,
     .m2 false 112 121 73, .m2 false 130 139 74, .m2 false 148 157 75, .m2 false 95 104 89, .m2
     false 113 122 90, .m2 false 131 140 91, .m2 false 149 158 92],
   [.fix true 99 [4], .fix true 108 [4], .fix true 117 [4, 5], .fix true 126 [4, 5], .fix true
     135 [4, 5, 6], .fix true 144 [4, 5, 6], .fix true 153 [4, 5, 6, 7], .fix true 100 [21],
     .fix true 109 [21], .fix true 118 [21, 22], .fix true 127 [21, 22], .fix true 136 [21, 22,
     23], .fix true 145 [21, 22, 23], .fix true 154 [21, 22, 23, 24], .fix true 101 [38], .fix
     true 110 [38], .fix true 119 [38, 39], .fix true 128 [38, 39], .fix true 137 [38, 39, 40],
     .fix true 146 [38, 39, 40], .fix true 155 [38, 39, 40, 41], .fix true 102 [55], .fix true
     111 [55], .fix true 120 [55, 56], .fix true 129 [55, 56], .fix true 138 [55, 56, 57], .fix
     true 147 [55, 56, 57], .fix true 156 [55, 56, 57, 58], .fix true 103 [72], .fix true 112
     [72], .fix true 121 [72, 73], .fix true 130 [72, 73], .fix true 139 [72, 73, 74], .fix true
     148 [72, 73, 74], .fix true 157 [72, 73, 74, 75], .fix true 104 [89], .fix true 113 [89],
     .fix true 122 [89, 90], .fix true 131 [89, 90], .fix true 140 [89, 90, 91], .fix true 149
     [89, 90, 91], .fix true 158 [89, 90, 91, 92]],
   [.cx 45 135, .cx 81 0, .cx 99 12, .cx 117 24, .cx 46 136, .cx 82 1, .cx 100 13, .cx 118 25,
     .cx 47 137, .cx 83 2, .cx 101 14, .cx 119 26, .cx 48 138, .cx 84 3, .cx 102 15, .cx 120 27,
     .cx 49 139, .cx 85 4, .cx 103 16, .cx 121 28, .cx 50 140, .cx 86 5, .cx 104 17, .cx 122 29],
   [.m1 false 135 8, .m1 true 81 9, .m1 true 90 10, .m1 true 99 11, .m1 true 108 12, .m1 true
     117 13, .m1 true 126 14, .m1 true 144 15, .m1 true 153 16, .m1 false 136 25, .m1 true 82
     26, .m1 true 91 27, .m1 true 100 28, .m1 true 109 29, .m1 true 118 30, .m1 true 127 31, .m1
     true 145 32, .m1 true 154 33, .m1 false 137 42, .m1 true 83 43, .m1 true 92 44, .m1 true
     101 45, .m1 true 110 46, .m1 true 119 47, .m1 true 128 48, .m1 true 146 49, .m1 true 155
     50, .m1 false 138 59, .m1 true 84 60, .m1 true 93 61, .m1 true 102 62, .m1 true 111 63, .m1
     true 120 64, .m1 true 129 65, .m1 true 147 66, .m1 true 156 67, .m1 false 139 76, .m1 true
     85 77, .m1 true 94 78, .m1 true 103 79, .m1 true 112 80, .m1 true 121 81, .m1 true 130 82,
     .m1 true 148 83, .m1 true 157 84, .m1 false 140 93, .m1 true 86 94, .m1 true 95 95, .m1
     true 104 96, .m1 true 113 97, .m1 true 122 98, .m1 true 131 99, .m1 true 149 100, .m1 true
     158 101],
   [.fix false 45 [9, 10, 11, 12, 13, 14, 15, 16], .fix true 0 [8], .fix true 12 [8], .fix true
     24 [8], .fix false 46 [26, 27, 28, 29, 30, 31, 32, 33], .fix true 1 [25], .fix true 13
     [25], .fix true 25 [25], .fix false 47 [43, 44, 45, 46, 47, 48, 49, 50], .fix true 2 [42],
     .fix true 14 [42], .fix true 26 [42], .fix false 48 [60, 61, 62, 63, 64, 65, 66, 67], .fix
     true 3 [59], .fix true 15 [59], .fix true 27 [59], .fix false 49 [77, 78, 79, 80, 81, 82,
     83, 84], .fix true 4 [76], .fix true 16 [76], .fix true 28 [76], .fix false 50 [94, 95, 96,
     97, 98, 99, 100, 101], .fix true 5 [93], .fix true 17 [93], .fix true 29 [93]],
   [.prep true 81, .prep true 90, .prep true 99, .prep true 108, .prep true 117, .prep true 126,
     .prep true 135, .prep true 144, .prep true 153, .prep true 82, .prep true 91, .prep true
     100, .prep true 109, .prep true 118, .prep true 127, .prep true 136, .prep true 145, .prep
     true 154, .prep true 83, .prep true 92, .prep true 101, .prep true 110, .prep true 119,
     .prep true 128, .prep true 137, .prep true 146, .prep true 155, .prep true 84, .prep true
     93, .prep true 102, .prep true 111, .prep true 120, .prep true 129, .prep true 138, .prep
     true 147, .prep true 156, .prep true 85, .prep true 94, .prep true 103, .prep true 112,
     .prep true 121, .prep true 130, .prep true 139, .prep true 148, .prep true 157, .prep true
     86, .prep true 95, .prep true 104, .prep true 113, .prep true 122, .prep true 131, .prep
     true 140, .prep true 149, .prep true 158],
   [.m2 false 81 90 102, .m2 false 99 108 103, .m2 false 117 126 104, .m2 false 135 144 105, .m2
     false 82 91 119, .m2 false 100 109 120, .m2 false 118 127 121, .m2 false 136 145 122, .m2
     false 83 92 136, .m2 false 101 110 137, .m2 false 119 128 138, .m2 false 137 146 139, .m2
     false 84 93 153, .m2 false 102 111 154, .m2 false 120 129 155, .m2 false 138 147 156, .m2
     false 85 94 170, .m2 false 103 112 171, .m2 false 121 130 172, .m2 false 139 148 173, .m2
     false 86 95 187, .m2 false 104 113 188, .m2 false 122 131 189, .m2 false 140 149 190],
   [.fix true 90 [102], .fix true 108 [103], .fix true 126 [104], .fix true 144 [105], .fix true
     91 [119], .fix true 109 [120], .fix true 127 [121], .fix true 145 [122], .fix true 92
     [136], .fix true 110 [137], .fix true 128 [138], .fix true 146 [139], .fix true 93 [153],
     .fix true 111 [154], .fix true 129 [155], .fix true 147 [156], .fix true 94 [170], .fix
     true 112 [171], .fix true 130 [172], .fix true 148 [173], .fix true 95 [187], .fix true 113
     [188], .fix true 131 [189], .fix true 149 [190]],
   [.m2 false 90 99 106, .m2 false 108 117 107, .m2 false 126 135 108, .m2 false 144 153 109,
     .m2 false 91 100 123, .m2 false 109 118 124, .m2 false 127 136 125, .m2 false 145 154 126,
     .m2 false 92 101 140, .m2 false 110 119 141, .m2 false 128 137 142, .m2 false 146 155 143,
     .m2 false 93 102 157, .m2 false 111 120 158, .m2 false 129 138 159, .m2 false 147 156 160,
     .m2 false 94 103 174, .m2 false 112 121 175, .m2 false 130 139 176, .m2 false 148 157 177,
     .m2 false 95 104 191, .m2 false 113 122 192, .m2 false 131 140 193, .m2 false 149 158 194],
   [.fix true 99 [106], .fix true 108 [106], .fix true 117 [106, 107], .fix true 126 [106, 107],
     .fix true 135 [106, 107, 108], .fix true 144 [106, 107, 108], .fix true 153 [106, 107, 108,
     109], .fix true 100 [123], .fix true 109 [123], .fix true 118 [123, 124], .fix true 127
     [123, 124], .fix true 136 [123, 124, 125], .fix true 145 [123, 124, 125], .fix true 154
     [123, 124, 125, 126], .fix true 101 [140], .fix true 110 [140], .fix true 119 [140, 141],
     .fix true 128 [140, 141], .fix true 137 [140, 141, 142], .fix true 146 [140, 141, 142],
     .fix true 155 [140, 141, 142, 143], .fix true 102 [157], .fix true 111 [157], .fix true 120
     [157, 158], .fix true 129 [157, 158], .fix true 138 [157, 158, 159], .fix true 147 [157,
     158, 159], .fix true 156 [157, 158, 159, 160], .fix true 103 [174], .fix true 112 [174],
     .fix true 121 [174, 175], .fix true 130 [174, 175], .fix true 139 [174, 175, 176], .fix
     true 148 [174, 175, 176], .fix true 157 [174, 175, 176, 177], .fix true 104 [191], .fix
     true 113 [191], .fix true 122 [191, 192], .fix true 131 [191, 192], .fix true 140 [191,
     192, 193], .fix true 149 [191, 192, 193], .fix true 158 [191, 192, 193, 194]],
   [.cx 51 144, .cx 90 6, .cx 99 12, .cx 126 30, .cx 52 145, .cx 91 7, .cx 100 13, .cx 127 31,
     .cx 53 146, .cx 92 8, .cx 101 14, .cx 128 32, .cx 54 147, .cx 93 9, .cx 102 15, .cx 129 33,
     .cx 55 148, .cx 94 10, .cx 103 16, .cx 130 34, .cx 56 149, .cx 95 11, .cx 104 17, .cx 131
     35],
   [.m1 false 144 110, .m1 true 81 111, .m1 true 90 112, .m1 true 99 113, .m1 true 108 114, .m1
     true 117 115, .m1 true 126 116, .m1 true 135 117, .m1 true 153 118, .m1 false 145 127, .m1
     true 82 128, .m1 true 91 129, .m1 true 100 130, .m1 true 109 131, .m1 true 118 132, .m1
     true 127 133, .m1 true 136 134, .m1 true 154 135, .m1 false 146 144, .m1 true 83 145, .m1
     true 92 146, .m1 true 101 147, .m1 true 110 148, .m1 true 119 149, .m1 true 128 150, .m1
     true 137 151, .m1 true 155 152, .m1 false 147 161, .m1 true 84 162, .m1 true 93 163, .m1
     true 102 164, .m1 true 111 165, .m1 true 120 166, .m1 true 129 167, .m1 true 138 168, .m1
     true 156 169, .m1 false 148 178, .m1 true 85 179, .m1 true 94 180, .m1 true 103 181, .m1
     true 112 182, .m1 true 121 183, .m1 true 130 184, .m1 true 139 185, .m1 true 157 186, .m1
     false 149 195, .m1 true 86 196, .m1 true 95 197, .m1 true 104 198, .m1 true 113 199, .m1
     true 122 200, .m1 true 131 201, .m1 true 140 202, .m1 true 158 203],
   [.fix false 51 [111, 112, 113, 114, 115, 116, 117, 118], .fix true 6 [110], .fix true 12
     [110], .fix true 30 [110], .fix false 52 [128, 129, 130, 131, 132, 133, 134, 135], .fix
     true 7 [127], .fix true 13 [127], .fix true 31 [127], .fix false 53 [145, 146, 147, 148,
     149, 150, 151, 152], .fix true 8 [144], .fix true 14 [144], .fix true 32 [144], .fix false
     54 [162, 163, 164, 165, 166, 167, 168, 169], .fix true 9 [161], .fix true 15 [161], .fix
     true 33 [161], .fix false 55 [179, 180, 181, 182, 183, 184, 185, 186], .fix true 10 [178],
     .fix true 16 [178], .fix true 34 [178], .fix false 56 [196, 197, 198, 199, 200, 201, 202,
     203], .fix true 11 [195], .fix true 17 [195], .fix true 35 [195]],
   [.prep true 81, .prep true 90, .prep true 99, .prep true 108, .prep true 117, .prep true 126,
     .prep true 135, .prep true 144, .prep true 153, .prep true 82, .prep true 91, .prep true
     100, .prep true 109, .prep true 118, .prep true 127, .prep true 136, .prep true 145, .prep
     true 154, .prep true 83, .prep true 92, .prep true 101, .prep true 110, .prep true 119,
     .prep true 128, .prep true 137, .prep true 146, .prep true 155, .prep true 84, .prep true
     93, .prep true 102, .prep true 111, .prep true 120, .prep true 129, .prep true 138, .prep
     true 147, .prep true 156, .prep true 85, .prep true 94, .prep true 103, .prep true 112,
     .prep true 121, .prep true 130, .prep true 139, .prep true 148, .prep true 157, .prep true
     86, .prep true 95, .prep true 104, .prep true 113, .prep true 122, .prep true 131, .prep
     true 140, .prep true 149, .prep true 158],
   [.m2 false 81 90 204, .m2 false 99 108 205, .m2 false 117 126 206, .m2 false 135 144 207, .m2
     false 82 91 221, .m2 false 100 109 222, .m2 false 118 127 223, .m2 false 136 145 224, .m2
     false 83 92 238, .m2 false 101 110 239, .m2 false 119 128 240, .m2 false 137 146 241, .m2
     false 84 93 255, .m2 false 102 111 256, .m2 false 120 129 257, .m2 false 138 147 258, .m2
     false 85 94 272, .m2 false 103 112 273, .m2 false 121 130 274, .m2 false 139 148 275, .m2
     false 86 95 289, .m2 false 104 113 290, .m2 false 122 131 291, .m2 false 140 149 292],
   [.fix true 90 [204], .fix true 108 [205], .fix true 126 [206], .fix true 144 [207], .fix true
     91 [221], .fix true 109 [222], .fix true 127 [223], .fix true 145 [224], .fix true 92
     [238], .fix true 110 [239], .fix true 128 [240], .fix true 146 [241], .fix true 93 [255],
     .fix true 111 [256], .fix true 129 [257], .fix true 147 [258], .fix true 94 [272], .fix
     true 112 [273], .fix true 130 [274], .fix true 148 [275], .fix true 95 [289], .fix true 113
     [290], .fix true 131 [291], .fix true 149 [292]]]

/-- Layers 20 to 39 of the circuit. -/
def prog1 : List (List Gate) :=
  [[.m2 false 90 99 208, .m2 false 108 117 209, .m2 false 126 135 210, .m2 false 144 153 211,
     .m2 false 91 100 225, .m2 false 109 118 226, .m2 false 127 136 227, .m2 false 145 154 228,
     .m2 false 92 101 242, .m2 false 110 119 243, .m2 false 128 137 244, .m2 false 146 155 245,
     .m2 false 93 102 259, .m2 false 111 120 260, .m2 false 129 138 261, .m2 false 147 156 262,
     .m2 false 94 103 276, .m2 false 112 121 277, .m2 false 130 139 278, .m2 false 148 157 279,
     .m2 false 95 104 293, .m2 false 113 122 294, .m2 false 131 140 295, .m2 false 149 158 296],
   [.fix true 99 [208], .fix true 108 [208], .fix true 117 [208, 209], .fix true 126 [208, 209],
     .fix true 135 [208, 209, 210], .fix true 144 [208, 209, 210], .fix true 153 [208, 209, 210,
     211], .fix true 100 [225], .fix true 109 [225], .fix true 118 [225, 226], .fix true 127
     [225, 226], .fix true 136 [225, 226, 227], .fix true 145 [225, 226, 227], .fix true 154
     [225, 226, 227, 228], .fix true 101 [242], .fix true 110 [242], .fix true 119 [242, 243],
     .fix true 128 [242, 243], .fix true 137 [242, 243, 244], .fix true 146 [242, 243, 244],
     .fix true 155 [242, 243, 244, 245], .fix true 102 [259], .fix true 111 [259], .fix true 120
     [259, 260], .fix true 129 [259, 260], .fix true 138 [259, 260, 261], .fix true 147 [259,
     260, 261], .fix true 156 [259, 260, 261, 262], .fix true 103 [276], .fix true 112 [276],
     .fix true 121 [276, 277], .fix true 130 [276, 277], .fix true 139 [276, 277, 278], .fix
     true 148 [276, 277, 278], .fix true 157 [276, 277, 278, 279], .fix true 104 [293], .fix
     true 113 [293], .fix true 122 [293, 294], .fix true 131 [293, 294], .fix true 140 [293,
     294, 295], .fix true 149 [293, 294, 295], .fix true 158 [293, 294, 295, 296]],
   [.cx 57 153, .cx 108 18, .cx 117 24, .cx 126 30, .cx 58 154, .cx 109 19, .cx 118 25, .cx 127
     31, .cx 59 155, .cx 110 20, .cx 119 26, .cx 128 32, .cx 60 156, .cx 111 21, .cx 120 27, .cx
     129 33, .cx 61 157, .cx 112 22, .cx 121 28, .cx 130 34, .cx 62 158, .cx 113 23, .cx 122 29,
     .cx 131 35],
   [.m1 false 153 212, .m1 true 81 213, .m1 true 90 214, .m1 true 99 215, .m1 true 108 216, .m1
     true 117 217, .m1 true 126 218, .m1 true 135 219, .m1 true 144 220, .m1 false 154 229, .m1
     true 82 230, .m1 true 91 231, .m1 true 100 232, .m1 true 109 233, .m1 true 118 234, .m1
     true 127 235, .m1 true 136 236, .m1 true 145 237, .m1 false 155 246, .m1 true 83 247, .m1
     true 92 248, .m1 true 101 249, .m1 true 110 250, .m1 true 119 251, .m1 true 128 252, .m1
     true 137 253, .m1 true 146 254, .m1 false 156 263, .m1 true 84 264, .m1 true 93 265, .m1
     true 102 266, .m1 true 111 267, .m1 true 120 268, .m1 true 129 269, .m1 true 138 270, .m1
     true 147 271, .m1 false 157 280, .m1 true 85 281, .m1 true 94 282, .m1 true 103 283, .m1
     true 112 284, .m1 true 121 285, .m1 true 130 286, .m1 true 139 287, .m1 true 148 288, .m1
     false 158 297, .m1 true 86 298, .m1 true 95 299, .m1 true 104 300, .m1 true 113 301, .m1
     true 122 302, .m1 true 131 303, .m1 true 140 304, .m1 true 149 305],
   [.fix false 57 [213, 214, 215, 216, 217, 218, 219, 220], .fix true 18 [212], .fix true 24
     [212], .fix true 30 [212], .fix false 58 [230, 231, 232, 233, 234, 235, 236, 237], .fix
     true 19 [229], .fix true 25 [229], .fix true 31 [229], .fix false 59 [247, 248, 249, 250,
     251, 252, 253, 254], .fix true 20 [246], .fix true 26 [246], .fix true 32 [246], .fix false
     60 [264, 265, 266, 267, 268, 269, 270, 271], .fix true 21 [263], .fix true 27 [263], .fix
     true 33 [263], .fix false 61 [281, 282, 283, 284, 285, 286, 287, 288], .fix true 22 [280],
     .fix true 28 [280], .fix true 34 [280], .fix false 62 [298, 299, 300, 301, 302, 303, 304,
     305], .fix true 23 [297], .fix true 29 [297], .fix true 35 [297]],
   [.prep true 135, .prep true 136, .prep true 137, .prep true 138, .prep true 139, .prep true
     140, .prep true 141, .prep true 142, .prep true 143, .prep true 144, .prep true 145, .prep
     true 146, .prep true 147, .prep true 148, .prep true 149, .prep true 150, .prep true 151,
     .prep true 152, .prep true 153, .prep true 154, .prep true 155, .prep true 156, .prep true
     157, .prep true 158, .prep true 159, .prep true 160, .prep true 161],
   [.m2 false 135 136 306, .m2 false 137 138 307, .m2 false 139 140 308, .m2 false 141 142 309,
     .m2 false 144 145 323, .m2 false 146 147 324, .m2 false 148 149 325, .m2 false 150 151 326,
     .m2 false 153 154 340, .m2 false 155 156 341, .m2 false 157 158 342, .m2 false 159 160 343],
   [.fix true 136 [306], .fix true 138 [307], .fix true 140 [308], .fix true 142 [309], .fix
     true 145 [323], .fix true 147 [324], .fix true 149 [325], .fix true 151 [326], .fix true
     154 [340], .fix true 156 [341], .fix true 158 [342], .fix true 160 [343]],
   [.m2 false 136 137 310, .m2 false 138 139 311, .m2 false 140 141 312, .m2 false 142 143 313,
     .m2 false 145 146 327, .m2 false 147 148 328, .m2 false 149 150 329, .m2 false 151 152 330,
     .m2 false 154 155 344, .m2 false 156 157 345, .m2 false 158 159 346, .m2 false 160 161 347],
   [.fix true 137 [310], .fix true 138 [310], .fix true 139 [310, 311], .fix true 140 [310,
     311], .fix true 141 [310, 311, 312], .fix true 142 [310, 311, 312], .fix true 143 [310,
     311, 312, 313], .fix true 146 [327], .fix true 147 [327], .fix true 148 [327, 328], .fix
     true 149 [327, 328], .fix true 150 [327, 328, 329], .fix true 151 [327, 328, 329], .fix
     true 152 [327, 328, 329, 330], .fix true 155 [344], .fix true 156 [344], .fix true 157
     [344, 345], .fix true 158 [344, 345], .fix true 159 [344, 345, 346], .fix true 160 [344,
     345, 346], .fix true 161 [344, 345, 346, 347]],
   [.cx 45 135, .cx 141 36, .cx 51 144, .cx 150 39, .cx 57 153, .cx 159 42],
   [.m1 false 135 314, .m1 true 136 315, .m1 true 137 316, .m1 true 138 317, .m1 true 139 318,
     .m1 true 140 319, .m1 true 141 320, .m1 true 142 321, .m1 true 143 322, .m1 false 144 331,
     .m1 true 145 332, .m1 true 146 333, .m1 true 147 334, .m1 true 148 335, .m1 true 149 336,
     .m1 true 150 337, .m1 true 151 338, .m1 true 152 339, .m1 false 153 348, .m1 true 154 349,
     .m1 true 155 350, .m1 true 156 351, .m1 true 157 352, .m1 true 158 353, .m1 true 159 354,
     .m1 true 160 355, .m1 true 161 356],
   [.fix false 45 [315, 316, 317, 318, 319, 320, 321, 322], .fix true 36 [314], .fix false 51
     [332, 333, 334, 335, 336, 337, 338, 339], .fix true 39 [331], .fix false 57 [349, 350, 351,
     352, 353, 354, 355, 356], .fix true 42 [348]],
   [.prep true 135, .prep true 136, .prep true 137, .prep true 138, .prep true 139, .prep true
     140, .prep true 141, .prep true 142, .prep true 143, .prep true 144, .prep true 145, .prep
     true 146, .prep true 147, .prep true 148, .prep true 149, .prep true 150, .prep true 151,
     .prep true 152, .prep true 153, .prep true 154, .prep true 155, .prep true 156, .prep true
     157, .prep true 158, .prep true 159, .prep true 160, .prep true 161],
   [.m2 false 135 136 357, .m2 false 137 138 358, .m2 false 139 140 359, .m2 false 141 142 360,
     .m2 false 144 145 374, .m2 false 146 147 375, .m2 false 148 149 376, .m2 false 150 151 377,
     .m2 false 153 154 391, .m2 false 155 156 392, .m2 false 157 158 393, .m2 false 159 160 394],
   [.fix true 136 [357], .fix true 138 [358], .fix true 140 [359], .fix true 142 [360], .fix
     true 145 [374], .fix true 147 [375], .fix true 149 [376], .fix true 151 [377], .fix true
     154 [391], .fix true 156 [392], .fix true 158 [393], .fix true 160 [394]],
   [.m2 false 136 137 361, .m2 false 138 139 362, .m2 false 140 141 363, .m2 false 142 143 364,
     .m2 false 145 146 378, .m2 false 147 148 379, .m2 false 149 150 380, .m2 false 151 152 381,
     .m2 false 154 155 395, .m2 false 156 157 396, .m2 false 158 159 397, .m2 false 160 161 398],
   [.fix true 137 [361], .fix true 138 [361], .fix true 139 [361, 362], .fix true 140 [361,
     362], .fix true 141 [361, 362, 363], .fix true 142 [361, 362, 363], .fix true 143 [361,
     362, 363, 364], .fix true 146 [378], .fix true 147 [378], .fix true 148 [378, 379], .fix
     true 149 [378, 379], .fix true 150 [378, 379, 380], .fix true 151 [378, 379, 380], .fix
     true 152 [378, 379, 380, 381], .fix true 155 [395], .fix true 156 [395], .fix true 157
     [395, 396], .fix true 158 [395, 396], .fix true 159 [395, 396, 397], .fix true 160 [395,
     396, 397], .fix true 161 [395, 396, 397, 398]],
   [.cx 46 136, .cx 142 37, .cx 52 145, .cx 151 40, .cx 58 154, .cx 160 43],
   [.m1 false 136 365, .m1 true 135 366, .m1 true 137 367, .m1 true 138 368, .m1 true 139 369,
     .m1 true 140 370, .m1 true 141 371, .m1 true 142 372, .m1 true 143 373, .m1 false 145 382,
     .m1 true 144 383, .m1 true 146 384, .m1 true 147 385, .m1 true 148 386, .m1 true 149 387,
     .m1 true 150 388, .m1 true 151 389, .m1 true 152 390, .m1 false 154 399, .m1 true 153 400,
     .m1 true 155 401, .m1 true 156 402, .m1 true 157 403, .m1 true 158 404, .m1 true 159 405,
     .m1 true 160 406, .m1 true 161 407]]

/-- Layers 40 to 59 of the circuit. -/
def prog2 : List (List Gate) :=
  [[.fix false 46 [366, 367, 368, 369, 370, 371, 372, 373], .fix true 37 [365], .fix false 52
     [383, 384, 385, 386, 387, 388, 389, 390], .fix true 40 [382], .fix false 58 [400, 401, 402,
     403, 404, 405, 406, 407], .fix true 43 [399]],
   [.prep true 135, .prep true 136, .prep true 137, .prep true 138, .prep true 139, .prep true
     140, .prep true 141, .prep true 142, .prep true 143, .prep true 144, .prep true 145, .prep
     true 146, .prep true 147, .prep true 148, .prep true 149, .prep true 150, .prep true 151,
     .prep true 152, .prep true 153, .prep true 154, .prep true 155, .prep true 156, .prep true
     157, .prep true 158, .prep true 159, .prep true 160, .prep true 161],
   [.m2 false 135 136 408, .m2 false 137 138 409, .m2 false 139 140 410, .m2 false 141 142 411,
     .m2 false 144 145 425, .m2 false 146 147 426, .m2 false 148 149 427, .m2 false 150 151 428,
     .m2 false 153 154 442, .m2 false 155 156 443, .m2 false 157 158 444, .m2 false 159 160 445],
   [.fix true 136 [408], .fix true 138 [409], .fix true 140 [410], .fix true 142 [411], .fix
     true 145 [425], .fix true 147 [426], .fix true 149 [427], .fix true 151 [428], .fix true
     154 [442], .fix true 156 [443], .fix true 158 [444], .fix true 160 [445]],
   [.m2 false 136 137 412, .m2 false 138 139 413, .m2 false 140 141 414, .m2 false 142 143 415,
     .m2 false 145 146 429, .m2 false 147 148 430, .m2 false 149 150 431, .m2 false 151 152 432,
     .m2 false 154 155 446, .m2 false 156 157 447, .m2 false 158 159 448, .m2 false 160 161 449],
   [.fix true 137 [412], .fix true 138 [412], .fix true 139 [412, 413], .fix true 140 [412,
     413], .fix true 141 [412, 413, 414], .fix true 142 [412, 413, 414], .fix true 143 [412,
     413, 414, 415], .fix true 146 [429], .fix true 147 [429], .fix true 148 [429, 430], .fix
     true 149 [429, 430], .fix true 150 [429, 430, 431], .fix true 151 [429, 430, 431], .fix
     true 152 [429, 430, 431, 432], .fix true 155 [446], .fix true 156 [446], .fix true 157
     [446, 447], .fix true 158 [446, 447], .fix true 159 [446, 447, 448], .fix true 160 [446,
     447, 448], .fix true 161 [446, 447, 448, 449]],
   [.cx 47 137, .cx 141 36, .cx 142 37, .cx 53 146, .cx 150 39, .cx 151 40, .cx 59 155, .cx 159
     42, .cx 160 43],
   [.m1 false 137 416, .m1 true 135 417, .m1 true 136 418, .m1 true 138 419, .m1 true 139 420,
     .m1 true 140 421, .m1 true 141 422, .m1 true 142 423, .m1 true 143 424, .m1 false 146 433,
     .m1 true 144 434, .m1 true 145 435, .m1 true 147 436, .m1 true 148 437, .m1 true 149 438,
     .m1 true 150 439, .m1 true 151 440, .m1 true 152 441, .m1 false 155 450, .m1 true 153 451,
     .m1 true 154 452, .m1 true 156 453, .m1 true 157 454, .m1 true 158 455, .m1 true 159 456,
     .m1 true 160 457, .m1 true 161 458],
   [.fix false 47 [417, 418, 419, 420, 421, 422, 423, 424], .fix true 36 [416], .fix true 37
     [416], .fix false 53 [434, 435, 436, 437, 438, 439, 440, 441], .fix true 39 [433], .fix
     true 40 [433], .fix false 59 [451, 452, 453, 454, 455, 456, 457, 458], .fix true 42 [450],
     .fix true 43 [450]],
   [.prep true 135, .prep true 136, .prep true 137, .prep true 138, .prep true 139, .prep true
     140, .prep true 141, .prep true 142, .prep true 143, .prep true 144, .prep true 145, .prep
     true 146, .prep true 147, .prep true 148, .prep true 149, .prep true 150, .prep true 151,
     .prep true 152, .prep true 153, .prep true 154, .prep true 155, .prep true 156, .prep true
     157, .prep true 158, .prep true 159, .prep true 160, .prep true 161],
   [.m2 false 135 136 459, .m2 false 137 138 460, .m2 false 139 140 461, .m2 false 141 142 462,
     .m2 false 144 145 476, .m2 false 146 147 477, .m2 false 148 149 478, .m2 false 150 151 479,
     .m2 false 153 154 493, .m2 false 155 156 494, .m2 false 157 158 495, .m2 false 159 160 496],
   [.fix true 136 [459], .fix true 138 [460], .fix true 140 [461], .fix true 142 [462], .fix
     true 145 [476], .fix true 147 [477], .fix true 149 [478], .fix true 151 [479], .fix true
     154 [493], .fix true 156 [494], .fix true 158 [495], .fix true 160 [496]],
   [.m2 false 136 137 463, .m2 false 138 139 464, .m2 false 140 141 465, .m2 false 142 143 466,
     .m2 false 145 146 480, .m2 false 147 148 481, .m2 false 149 150 482, .m2 false 151 152 483,
     .m2 false 154 155 497, .m2 false 156 157 498, .m2 false 158 159 499, .m2 false 160 161 500],
   [.fix true 137 [463], .fix true 138 [463], .fix true 139 [463, 464], .fix true 140 [463,
     464], .fix true 141 [463, 464, 465], .fix true 142 [463, 464, 465], .fix true 143 [463,
     464, 465, 466], .fix true 146 [480], .fix true 147 [480], .fix true 148 [480, 481], .fix
     true 149 [480, 481], .fix true 150 [480, 481, 482], .fix true 151 [480, 481, 482], .fix
     true 152 [480, 481, 482, 483], .fix true 155 [497], .fix true 156 [497], .fix true 157
     [497, 498], .fix true 158 [497, 498], .fix true 159 [497, 498, 499], .fix true 160 [497,
     498, 499], .fix true 161 [497, 498, 499, 500]],
   [.cx 48 138, .cx 143 38, .cx 54 147, .cx 152 41, .cx 60 156, .cx 161 44],
   [.m1 false 138 467, .m1 true 135 468, .m1 true 136 469, .m1 true 137 470, .m1 true 139 471,
     .m1 true 140 472, .m1 true 141 473, .m1 true 142 474, .m1 true 143 475, .m1 false 147 484,
     .m1 true 144 485, .m1 true 145 486, .m1 true 146 487, .m1 true 148 488, .m1 true 149 489,
     .m1 true 150 490, .m1 true 151 491, .m1 true 152 492, .m1 false 156 501, .m1 true 153 502,
     .m1 true 154 503, .m1 true 155 504, .m1 true 157 505, .m1 true 158 506, .m1 true 159 507,
     .m1 true 160 508, .m1 true 161 509],
   [.fix false 48 [468, 469, 470, 471, 472, 473, 474, 475], .fix true 38 [467], .fix false 54
     [485, 486, 487, 488, 489, 490, 491, 492], .fix true 41 [484], .fix false 60 [502, 503, 504,
     505, 506, 507, 508, 509], .fix true 44 [501]],
   [.prep true 135, .prep true 136, .prep true 137, .prep true 138, .prep true 139, .prep true
     140, .prep true 141, .prep true 142, .prep true 143, .prep true 144, .prep true 145, .prep
     true 146, .prep true 147, .prep true 148, .prep true 149, .prep true 150, .prep true 151,
     .prep true 152, .prep true 153, .prep true 154, .prep true 155, .prep true 156, .prep true
     157, .prep true 158, .prep true 159, .prep true 160, .prep true 161],
   [.m2 false 135 136 510, .m2 false 137 138 511, .m2 false 139 140 512, .m2 false 141 142 513,
     .m2 false 144 145 527, .m2 false 146 147 528, .m2 false 148 149 529, .m2 false 150 151 530,
     .m2 false 153 154 544, .m2 false 155 156 545, .m2 false 157 158 546, .m2 false 159 160 547],
   [.fix true 136 [510], .fix true 138 [511], .fix true 140 [512], .fix true 142 [513], .fix
     true 145 [527], .fix true 147 [528], .fix true 149 [529], .fix true 151 [530], .fix true
     154 [544], .fix true 156 [545], .fix true 158 [546], .fix true 160 [547]]]

/-- Layers 60 to 79 of the circuit. -/
def prog3 : List (List Gate) :=
  [[.m2 false 136 137 514, .m2 false 138 139 515, .m2 false 140 141 516, .m2 false 142 143 517,
     .m2 false 145 146 531, .m2 false 147 148 532, .m2 false 149 150 533, .m2 false 151 152 534,
     .m2 false 154 155 548, .m2 false 156 157 549, .m2 false 158 159 550, .m2 false 160 161 551],
   [.fix true 137 [514], .fix true 138 [514], .fix true 139 [514, 515], .fix true 140 [514,
     515], .fix true 141 [514, 515, 516], .fix true 142 [514, 515, 516], .fix true 143 [514,
     515, 516, 517], .fix true 146 [531], .fix true 147 [531], .fix true 148 [531, 532], .fix
     true 149 [531, 532], .fix true 150 [531, 532, 533], .fix true 151 [531, 532, 533], .fix
     true 152 [531, 532, 533, 534], .fix true 155 [548], .fix true 156 [548], .fix true 157
     [548, 549], .fix true 158 [548, 549], .fix true 159 [548, 549, 550], .fix true 160 [548,
     549, 550], .fix true 161 [548, 549, 550, 551]],
   [.cx 49 139, .cx 141 36, .cx 143 38, .cx 55 148, .cx 150 39, .cx 152 41, .cx 61 157, .cx 159
     42, .cx 161 44],
   [.m1 false 139 518, .m1 true 135 519, .m1 true 136 520, .m1 true 137 521, .m1 true 138 522,
     .m1 true 140 523, .m1 true 141 524, .m1 true 142 525, .m1 true 143 526, .m1 false 148 535,
     .m1 true 144 536, .m1 true 145 537, .m1 true 146 538, .m1 true 147 539, .m1 true 149 540,
     .m1 true 150 541, .m1 true 151 542, .m1 true 152 543, .m1 false 157 552, .m1 true 153 553,
     .m1 true 154 554, .m1 true 155 555, .m1 true 156 556, .m1 true 158 557, .m1 true 159 558,
     .m1 true 160 559, .m1 true 161 560],
   [.fix false 49 [519, 520, 521, 522, 523, 524, 525, 526], .fix true 36 [518], .fix true 38
     [518], .fix false 55 [536, 537, 538, 539, 540, 541, 542, 543], .fix true 39 [535], .fix
     true 41 [535], .fix false 61 [553, 554, 555, 556, 557, 558, 559, 560], .fix true 42 [552],
     .fix true 44 [552]],
   [.prep true 135, .prep true 136, .prep true 137, .prep true 138, .prep true 139, .prep true
     140, .prep true 141, .prep true 142, .prep true 143, .prep true 144, .prep true 145, .prep
     true 146, .prep true 147, .prep true 148, .prep true 149, .prep true 150, .prep true 151,
     .prep true 152, .prep true 153, .prep true 154, .prep true 155, .prep true 156, .prep true
     157, .prep true 158, .prep true 159, .prep true 160, .prep true 161],
   [.m2 false 135 136 561, .m2 false 137 138 562, .m2 false 139 140 563, .m2 false 141 142 564,
     .m2 false 144 145 578, .m2 false 146 147 579, .m2 false 148 149 580, .m2 false 150 151 581,
     .m2 false 153 154 595, .m2 false 155 156 596, .m2 false 157 158 597, .m2 false 159 160 598],
   [.fix true 136 [561], .fix true 138 [562], .fix true 140 [563], .fix true 142 [564], .fix
     true 145 [578], .fix true 147 [579], .fix true 149 [580], .fix true 151 [581], .fix true
     154 [595], .fix true 156 [596], .fix true 158 [597], .fix true 160 [598]],
   [.m2 false 136 137 565, .m2 false 138 139 566, .m2 false 140 141 567, .m2 false 142 143 568,
     .m2 false 145 146 582, .m2 false 147 148 583, .m2 false 149 150 584, .m2 false 151 152 585,
     .m2 false 154 155 599, .m2 false 156 157 600, .m2 false 158 159 601, .m2 false 160 161 602],
   [.fix true 137 [565], .fix true 138 [565], .fix true 139 [565, 566], .fix true 140 [565,
     566], .fix true 141 [565, 566, 567], .fix true 142 [565, 566, 567], .fix true 143 [565,
     566, 567, 568], .fix true 146 [582], .fix true 147 [582], .fix true 148 [582, 583], .fix
     true 149 [582, 583], .fix true 150 [582, 583, 584], .fix true 151 [582, 583, 584], .fix
     true 152 [582, 583, 584, 585], .fix true 155 [599], .fix true 156 [599], .fix true 157
     [599, 600], .fix true 158 [599, 600], .fix true 159 [599, 600, 601], .fix true 160 [599,
     600, 601], .fix true 161 [599, 600, 601, 602]],
   [.cx 50 140, .cx 142 37, .cx 143 38, .cx 56 149, .cx 151 40, .cx 152 41, .cx 62 158, .cx 160
     43, .cx 161 44],
   [.m1 false 140 569, .m1 true 135 570, .m1 true 136 571, .m1 true 137 572, .m1 true 138 573,
     .m1 true 139 574, .m1 true 141 575, .m1 true 142 576, .m1 true 143 577, .m1 false 149 586,
     .m1 true 144 587, .m1 true 145 588, .m1 true 146 589, .m1 true 147 590, .m1 true 148 591,
     .m1 true 150 592, .m1 true 151 593, .m1 true 152 594, .m1 false 158 603, .m1 true 153 604,
     .m1 true 154 605, .m1 true 155 606, .m1 true 156 607, .m1 true 157 608, .m1 true 159 609,
     .m1 true 160 610, .m1 true 161 611],
   [.fix false 50 [570, 571, 572, 573, 574, 575, 576, 577], .fix true 37 [569], .fix true 38
     [569], .fix false 56 [587, 588, 589, 590, 591, 592, 593, 594], .fix true 40 [586], .fix
     true 41 [586], .fix false 62 [604, 605, 606, 607, 608, 609, 610, 611], .fix true 43 [603],
     .fix true 44 [603]],
   [.m1 true 45 612, .m1 true 46 613, .m1 true 47 614, .m1 true 48 615, .m1 true 49 616, .m1
     true 50 617, .m1 true 51 618, .m1 true 52 619, .m1 true 53 620, .m1 true 54 621, .m1 true
     55 622, .m1 true 56 623, .m1 true 57 624, .m1 true 58 625, .m1 true 59 626, .m1 true 60
     627, .m1 true 61 628, .m1 true 62 629],
   [.prep false 63, .prep false 64, .prep false 65, .prep false 66, .prep false 67, .prep false
     68, .prep false 69, .prep false 70, .prep false 71, .prep false 72, .prep false 73, .prep
     false 74, .prep false 75, .prep false 76, .prep false 77, .prep false 78, .prep false 79,
     .prep false 80],
   [.prep false 87, .prep false 96, .prep false 105, .prep false 114, .prep false 123, .prep
     false 132, .prep false 141, .prep false 150, .prep false 159, .prep false 88, .prep false
     97, .prep false 106, .prep false 115, .prep false 124, .prep false 133, .prep false 142,
     .prep false 151, .prep false 160, .prep false 89, .prep false 98, .prep false 107, .prep
     false 116, .prep false 125, .prep false 134, .prep false 143, .prep false 152, .prep false
     161],
   [.m2 true 87 96 630, .m2 true 105 114 631, .m2 true 123 132 632, .m2 true 141 150 633, .m2
     true 88 97 647, .m2 true 106 115 648, .m2 true 124 133 649, .m2 true 142 151 650, .m2 true
     89 98 664, .m2 true 107 116 665, .m2 true 125 134 666, .m2 true 143 152 667],
   [.fix false 96 [630], .fix false 114 [631], .fix false 132 [632], .fix false 150 [633], .fix
     false 97 [647], .fix false 115 [648], .fix false 133 [649], .fix false 151 [650], .fix
     false 98 [664], .fix false 116 [665], .fix false 134 [666], .fix false 152 [667]],
   [.m2 true 96 105 634, .m2 true 114 123 635, .m2 true 132 141 636, .m2 true 150 159 637, .m2
     true 97 106 651, .m2 true 115 124 652, .m2 true 133 142 653, .m2 true 151 160 654, .m2 true
     98 107 668, .m2 true 116 125 669, .m2 true 134 143 670, .m2 true 152 161 671],
   [.fix false 105 [634], .fix false 114 [634], .fix false 123 [634, 635], .fix false 132 [634,
     635], .fix false 141 [634, 635, 636], .fix false 150 [634, 635, 636], .fix false 159 [634,
     635, 636, 637], .fix false 106 [651], .fix false 115 [651], .fix false 124 [651, 652], .fix
     false 133 [651, 652], .fix false 142 [651, 652, 653], .fix false 151 [651, 652, 653], .fix
     false 160 [651, 652, 653, 654], .fix false 107 [668], .fix false 116 [668], .fix false 125
     [668, 669], .fix false 134 [668, 669], .fix false 143 [668, 669, 670], .fix false 152 [668,
     669, 670], .fix false 161 [668, 669, 670, 671]]]

/-- Layers 80 to 99 of the circuit. -/
def prog4 : List (List Gate) :=
  [[.cx 87 63, .cx 36 141, .cx 88 64, .cx 37 142, .cx 89 65, .cx 38 143],
   [.m1 true 87 638, .m1 false 96 639, .m1 false 105 640, .m1 false 114 641, .m1 false 123 642,
     .m1 false 132 643, .m1 false 141 644, .m1 false 150 645, .m1 false 159 646, .m1 true 88
     655, .m1 false 97 656, .m1 false 106 657, .m1 false 115 658, .m1 false 124 659, .m1 false
     133 660, .m1 false 142 661, .m1 false 151 662, .m1 false 160 663, .m1 true 89 672, .m1
     false 98 673, .m1 false 107 674, .m1 false 116 675, .m1 false 125 676, .m1 false 134 677,
     .m1 false 143 678, .m1 false 152 679, .m1 false 161 680],
   [.fix true 63 [639, 640, 641, 642, 643, 644, 645, 646], .fix false 36 [638], .fix true 64
     [656, 657, 658, 659, 660, 661, 662, 663], .fix false 37 [655], .fix true 65 [673, 674, 675,
     676, 677, 678, 679, 680], .fix false 38 [672]],
   [.prep false 87, .prep false 96, .prep false 105, .prep false 114, .prep false 123, .prep
     false 132, .prep false 141, .prep false 150, .prep false 159, .prep false 88, .prep false
     97, .prep false 106, .prep false 115, .prep false 124, .prep false 133, .prep false 142,
     .prep false 151, .prep false 160, .prep false 89, .prep false 98, .prep false 107, .prep
     false 116, .prep false 125, .prep false 134, .prep false 143, .prep false 152, .prep false
     161],
   [.m2 true 87 96 681, .m2 true 105 114 682, .m2 true 123 132 683, .m2 true 141 150 684, .m2
     true 88 97 698, .m2 true 106 115 699, .m2 true 124 133 700, .m2 true 142 151 701, .m2 true
     89 98 715, .m2 true 107 116 716, .m2 true 125 134 717, .m2 true 143 152 718],
   [.fix false 96 [681], .fix false 114 [682], .fix false 132 [683], .fix false 150 [684], .fix
     false 97 [698], .fix false 115 [699], .fix false 133 [700], .fix false 151 [701], .fix
     false 98 [715], .fix false 116 [716], .fix false 134 [717], .fix false 152 [718]],
   [.m2 true 96 105 685, .m2 true 114 123 686, .m2 true 132 141 687, .m2 true 150 159 688, .m2
     true 97 106 702, .m2 true 115 124 703, .m2 true 133 142 704, .m2 true 151 160 705, .m2 true
     98 107 719, .m2 true 116 125 720, .m2 true 134 143 721, .m2 true 152 161 722],
   [.fix false 105 [685], .fix false 114 [685], .fix false 123 [685, 686], .fix false 132 [685,
     686], .fix false 141 [685, 686, 687], .fix false 150 [685, 686, 687], .fix false 159 [685,
     686, 687, 688], .fix false 106 [702], .fix false 115 [702], .fix false 124 [702, 703], .fix
     false 133 [702, 703], .fix false 142 [702, 703, 704], .fix false 151 [702, 703, 704], .fix
     false 160 [702, 703, 704, 705], .fix false 107 [719], .fix false 116 [719], .fix false 125
     [719, 720], .fix false 134 [719, 720], .fix false 143 [719, 720, 721], .fix false 152 [719,
     720, 721], .fix false 161 [719, 720, 721, 722]],
   [.cx 96 66, .cx 39 150, .cx 97 67, .cx 40 151, .cx 98 68, .cx 41 152],
   [.m1 true 96 689, .m1 false 87 690, .m1 false 105 691, .m1 false 114 692, .m1 false 123 693,
     .m1 false 132 694, .m1 false 141 695, .m1 false 150 696, .m1 false 159 697, .m1 true 97
     706, .m1 false 88 707, .m1 false 106 708, .m1 false 115 709, .m1 false 124 710, .m1 false
     133 711, .m1 false 142 712, .m1 false 151 713, .m1 false 160 714, .m1 true 98 723, .m1
     false 89 724, .m1 false 107 725, .m1 false 116 726, .m1 false 125 727, .m1 false 134 728,
     .m1 false 143 729, .m1 false 152 730, .m1 false 161 731],
   [.fix true 66 [690, 691, 692, 693, 694, 695, 696, 697], .fix false 39 [689], .fix true 67
     [707, 708, 709, 710, 711, 712, 713, 714], .fix false 40 [706], .fix true 68 [724, 725, 726,
     727, 728, 729, 730, 731], .fix false 41 [723]],
   [.prep false 87, .prep false 96, .prep false 105, .prep false 114, .prep false 123, .prep
     false 132, .prep false 141, .prep false 150, .prep false 159, .prep false 88, .prep false
     97, .prep false 106, .prep false 115, .prep false 124, .prep false 133, .prep false 142,
     .prep false 151, .prep false 160, .prep false 89, .prep false 98, .prep false 107, .prep
     false 116, .prep false 125, .prep false 134, .prep false 143, .prep false 152, .prep false
     161],
   [.m2 true 87 96 732, .m2 true 105 114 733, .m2 true 123 132 734, .m2 true 141 150 735, .m2
     true 88 97 749, .m2 true 106 115 750, .m2 true 124 133 751, .m2 true 142 151 752, .m2 true
     89 98 766, .m2 true 107 116 767, .m2 true 125 134 768, .m2 true 143 152 769],
   [.fix false 96 [732], .fix false 114 [733], .fix false 132 [734], .fix false 150 [735], .fix
     false 97 [749], .fix false 115 [750], .fix false 133 [751], .fix false 151 [752], .fix
     false 98 [766], .fix false 116 [767], .fix false 134 [768], .fix false 152 [769]],
   [.m2 true 96 105 736, .m2 true 114 123 737, .m2 true 132 141 738, .m2 true 150 159 739, .m2
     true 97 106 753, .m2 true 115 124 754, .m2 true 133 142 755, .m2 true 151 160 756, .m2 true
     98 107 770, .m2 true 116 125 771, .m2 true 134 143 772, .m2 true 152 161 773],
   [.fix false 105 [736], .fix false 114 [736], .fix false 123 [736, 737], .fix false 132 [736,
     737], .fix false 141 [736, 737, 738], .fix false 150 [736, 737, 738], .fix false 159 [736,
     737, 738, 739], .fix false 106 [753], .fix false 115 [753], .fix false 124 [753, 754], .fix
     false 133 [753, 754], .fix false 142 [753, 754, 755], .fix false 151 [753, 754, 755], .fix
     false 160 [753, 754, 755, 756], .fix false 107 [770], .fix false 116 [770], .fix false 125
     [770, 771], .fix false 134 [770, 771], .fix false 143 [770, 771, 772], .fix false 152 [770,
     771, 772], .fix false 161 [770, 771, 772, 773]],
   [.cx 105 69, .cx 36 141, .cx 39 150, .cx 106 70, .cx 37 142, .cx 40 151, .cx 107 71, .cx 38
     143, .cx 41 152],
   [.m1 true 105 740, .m1 false 87 741, .m1 false 96 742, .m1 false 114 743, .m1 false 123 744,
     .m1 false 132 745, .m1 false 141 746, .m1 false 150 747, .m1 false 159 748, .m1 true 106
     757, .m1 false 88 758, .m1 false 97 759, .m1 false 115 760, .m1 false 124 761, .m1 false
     133 762, .m1 false 142 763, .m1 false 151 764, .m1 false 160 765, .m1 true 107 774, .m1
     false 89 775, .m1 false 98 776, .m1 false 116 777, .m1 false 125 778, .m1 false 134 779,
     .m1 false 143 780, .m1 false 152 781, .m1 false 161 782],
   [.fix true 69 [741, 742, 743, 744, 745, 746, 747, 748], .fix false 36 [740], .fix false 39
     [740], .fix true 70 [758, 759, 760, 761, 762, 763, 764, 765], .fix false 37 [757], .fix
     false 40 [757], .fix true 71 [775, 776, 777, 778, 779, 780, 781, 782], .fix false 38 [774],
     .fix false 41 [774]],
   [.prep false 87, .prep false 96, .prep false 105, .prep false 114, .prep false 123, .prep
     false 132, .prep false 141, .prep false 150, .prep false 159, .prep false 88, .prep false
     97, .prep false 106, .prep false 115, .prep false 124, .prep false 133, .prep false 142,
     .prep false 151, .prep false 160, .prep false 89, .prep false 98, .prep false 107, .prep
     false 116, .prep false 125, .prep false 134, .prep false 143, .prep false 152, .prep false
     161]]

/-- Layers 100 to 119 of the circuit. -/
def prog5 : List (List Gate) :=
  [[.m2 true 87 96 783, .m2 true 105 114 784, .m2 true 123 132 785, .m2 true 141 150 786, .m2
     true 88 97 800, .m2 true 106 115 801, .m2 true 124 133 802, .m2 true 142 151 803, .m2 true
     89 98 817, .m2 true 107 116 818, .m2 true 125 134 819, .m2 true 143 152 820],
   [.fix false 96 [783], .fix false 114 [784], .fix false 132 [785], .fix false 150 [786], .fix
     false 97 [800], .fix false 115 [801], .fix false 133 [802], .fix false 151 [803], .fix
     false 98 [817], .fix false 116 [818], .fix false 134 [819], .fix false 152 [820]],
   [.m2 true 96 105 787, .m2 true 114 123 788, .m2 true 132 141 789, .m2 true 150 159 790, .m2
     true 97 106 804, .m2 true 115 124 805, .m2 true 133 142 806, .m2 true 151 160 807, .m2 true
     98 107 821, .m2 true 116 125 822, .m2 true 134 143 823, .m2 true 152 161 824],
   [.fix false 105 [787], .fix false 114 [787], .fix false 123 [787, 788], .fix false 132 [787,
     788], .fix false 141 [787, 788, 789], .fix false 150 [787, 788, 789], .fix false 159 [787,
     788, 789, 790], .fix false 106 [804], .fix false 115 [804], .fix false 124 [804, 805], .fix
     false 133 [804, 805], .fix false 142 [804, 805, 806], .fix false 151 [804, 805, 806], .fix
     false 160 [804, 805, 806, 807], .fix false 107 [821], .fix false 116 [821], .fix false 125
     [821, 822], .fix false 134 [821, 822], .fix false 143 [821, 822, 823], .fix false 152 [821,
     822, 823], .fix false 161 [821, 822, 823, 824]],
   [.cx 114 72, .cx 42 159, .cx 115 73, .cx 43 160, .cx 116 74, .cx 44 161],
   [.m1 true 114 791, .m1 false 87 792, .m1 false 96 793, .m1 false 105 794, .m1 false 123 795,
     .m1 false 132 796, .m1 false 141 797, .m1 false 150 798, .m1 false 159 799, .m1 true 115
     808, .m1 false 88 809, .m1 false 97 810, .m1 false 106 811, .m1 false 124 812, .m1 false
     133 813, .m1 false 142 814, .m1 false 151 815, .m1 false 160 816, .m1 true 116 825, .m1
     false 89 826, .m1 false 98 827, .m1 false 107 828, .m1 false 125 829, .m1 false 134 830,
     .m1 false 143 831, .m1 false 152 832, .m1 false 161 833],
   [.fix true 72 [792, 793, 794, 795, 796, 797, 798, 799], .fix false 42 [791], .fix true 73
     [809, 810, 811, 812, 813, 814, 815, 816], .fix false 43 [808], .fix true 74 [826, 827, 828,
     829, 830, 831, 832, 833], .fix false 44 [825]],
   [.prep false 87, .prep false 96, .prep false 105, .prep false 114, .prep false 123, .prep
     false 132, .prep false 141, .prep false 150, .prep false 159, .prep false 88, .prep false
     97, .prep false 106, .prep false 115, .prep false 124, .prep false 133, .prep false 142,
     .prep false 151, .prep false 160, .prep false 89, .prep false 98, .prep false 107, .prep
     false 116, .prep false 125, .prep false 134, .prep false 143, .prep false 152, .prep false
     161],
   [.m2 true 87 96 834, .m2 true 105 114 835, .m2 true 123 132 836, .m2 true 141 150 837, .m2
     true 88 97 851, .m2 true 106 115 852, .m2 true 124 133 853, .m2 true 142 151 854, .m2 true
     89 98 868, .m2 true 107 116 869, .m2 true 125 134 870, .m2 true 143 152 871],
   [.fix false 96 [834], .fix false 114 [835], .fix false 132 [836], .fix false 150 [837], .fix
     false 97 [851], .fix false 115 [852], .fix false 133 [853], .fix false 151 [854], .fix
     false 98 [868], .fix false 116 [869], .fix false 134 [870], .fix false 152 [871]],
   [.m2 true 96 105 838, .m2 true 114 123 839, .m2 true 132 141 840, .m2 true 150 159 841, .m2
     true 97 106 855, .m2 true 115 124 856, .m2 true 133 142 857, .m2 true 151 160 858, .m2 true
     98 107 872, .m2 true 116 125 873, .m2 true 134 143 874, .m2 true 152 161 875],
   [.fix false 105 [838], .fix false 114 [838], .fix false 123 [838, 839], .fix false 132 [838,
     839], .fix false 141 [838, 839, 840], .fix false 150 [838, 839, 840], .fix false 159 [838,
     839, 840, 841], .fix false 106 [855], .fix false 115 [855], .fix false 124 [855, 856], .fix
     false 133 [855, 856], .fix false 142 [855, 856, 857], .fix false 151 [855, 856, 857], .fix
     false 160 [855, 856, 857, 858], .fix false 107 [872], .fix false 116 [872], .fix false 125
     [872, 873], .fix false 134 [872, 873], .fix false 143 [872, 873, 874], .fix false 152 [872,
     873, 874], .fix false 161 [872, 873, 874, 875]],
   [.cx 123 75, .cx 36 141, .cx 42 159, .cx 124 76, .cx 37 142, .cx 43 160, .cx 125 77, .cx 38
     143, .cx 44 161],
   [.m1 true 123 842, .m1 false 87 843, .m1 false 96 844, .m1 false 105 845, .m1 false 114 846,
     .m1 false 132 847, .m1 false 141 848, .m1 false 150 849, .m1 false 159 850, .m1 true 124
     859, .m1 false 88 860, .m1 false 97 861, .m1 false 106 862, .m1 false 115 863, .m1 false
     133 864, .m1 false 142 865, .m1 false 151 866, .m1 false 160 867, .m1 true 125 876, .m1
     false 89 877, .m1 false 98 878, .m1 false 107 879, .m1 false 116 880, .m1 false 134 881,
     .m1 false 143 882, .m1 false 152 883, .m1 false 161 884],
   [.fix true 75 [843, 844, 845, 846, 847, 848, 849, 850], .fix false 36 [842], .fix false 42
     [842], .fix true 76 [860, 861, 862, 863, 864, 865, 866, 867], .fix false 37 [859], .fix
     false 43 [859], .fix true 77 [877, 878, 879, 880, 881, 882, 883, 884], .fix false 38 [876],
     .fix false 44 [876]],
   [.prep false 87, .prep false 96, .prep false 105, .prep false 114, .prep false 123, .prep
     false 132, .prep false 141, .prep false 150, .prep false 159, .prep false 88, .prep false
     97, .prep false 106, .prep false 115, .prep false 124, .prep false 133, .prep false 142,
     .prep false 151, .prep false 160, .prep false 89, .prep false 98, .prep false 107, .prep
     false 116, .prep false 125, .prep false 134, .prep false 143, .prep false 152, .prep false
     161],
   [.m2 true 87 96 885, .m2 true 105 114 886, .m2 true 123 132 887, .m2 true 141 150 888, .m2
     true 88 97 902, .m2 true 106 115 903, .m2 true 124 133 904, .m2 true 142 151 905, .m2 true
     89 98 919, .m2 true 107 116 920, .m2 true 125 134 921, .m2 true 143 152 922],
   [.fix false 96 [885], .fix false 114 [886], .fix false 132 [887], .fix false 150 [888], .fix
     false 97 [902], .fix false 115 [903], .fix false 133 [904], .fix false 151 [905], .fix
     false 98 [919], .fix false 116 [920], .fix false 134 [921], .fix false 152 [922]],
   [.m2 true 96 105 889, .m2 true 114 123 890, .m2 true 132 141 891, .m2 true 150 159 892, .m2
     true 97 106 906, .m2 true 115 124 907, .m2 true 133 142 908, .m2 true 151 160 909, .m2 true
     98 107 923, .m2 true 116 125 924, .m2 true 134 143 925, .m2 true 152 161 926],
   [.fix false 105 [889], .fix false 114 [889], .fix false 123 [889, 890], .fix false 132 [889,
     890], .fix false 141 [889, 890, 891], .fix false 150 [889, 890, 891], .fix false 159 [889,
     890, 891, 892], .fix false 106 [906], .fix false 115 [906], .fix false 124 [906, 907], .fix
     false 133 [906, 907], .fix false 142 [906, 907, 908], .fix false 151 [906, 907, 908], .fix
     false 160 [906, 907, 908, 909], .fix false 107 [923], .fix false 116 [923], .fix false 125
     [923, 924], .fix false 134 [923, 924], .fix false 143 [923, 924, 925], .fix false 152 [923,
     924, 925], .fix false 161 [923, 924, 925, 926]]]

/-- Layers 120 to 139 of the circuit. -/
def prog6 : List (List Gate) :=
  [[.cx 132 78, .cx 39 150, .cx 42 159, .cx 133 79, .cx 40 151, .cx 43 160, .cx 134 80, .cx 41
     152, .cx 44 161],
   [.m1 true 132 893, .m1 false 87 894, .m1 false 96 895, .m1 false 105 896, .m1 false 114 897,
     .m1 false 123 898, .m1 false 141 899, .m1 false 150 900, .m1 false 159 901, .m1 true 133
     910, .m1 false 88 911, .m1 false 97 912, .m1 false 106 913, .m1 false 115 914, .m1 false
     124 915, .m1 false 142 916, .m1 false 151 917, .m1 false 160 918, .m1 true 134 927, .m1
     false 89 928, .m1 false 98 929, .m1 false 107 930, .m1 false 116 931, .m1 false 125 932,
     .m1 false 143 933, .m1 false 152 934, .m1 false 161 935],
   [.fix true 78 [894, 895, 896, 897, 898, 899, 900, 901], .fix false 39 [893], .fix false 42
     [893], .fix true 79 [911, 912, 913, 914, 915, 916, 917, 918], .fix false 40 [910], .fix
     false 43 [910], .fix true 80 [928, 929, 930, 931, 932, 933, 934, 935], .fix false 41 [927],
     .fix false 44 [927]],
   [.prep false 81, .prep false 82, .prep false 83, .prep false 84, .prep false 85, .prep false
     86, .prep false 87, .prep false 88, .prep false 89, .prep false 90, .prep false 91, .prep
     false 92, .prep false 93, .prep false 94, .prep false 95, .prep false 96, .prep false 97,
     .prep false 98, .prep false 99, .prep false 100, .prep false 101, .prep false 102, .prep
     false 103, .prep false 104, .prep false 105, .prep false 106, .prep false 107, .prep false
     108, .prep false 109, .prep false 110, .prep false 111, .prep false 112, .prep false 113,
     .prep false 114, .prep false 115, .prep false 116, .prep false 117, .prep false 118, .prep
     false 119, .prep false 120, .prep false 121, .prep false 122, .prep false 123, .prep false
     124, .prep false 125, .prep false 126, .prep false 127, .prep false 128, .prep false 129,
     .prep false 130, .prep false 131, .prep false 132, .prep false 133, .prep false 134],
   [.m2 true 81 82 936, .m2 true 83 84 937, .m2 true 85 86 938, .m2 true 87 88 939, .m2 true 90
     91 953, .m2 true 92 93 954, .m2 true 94 95 955, .m2 true 96 97 956, .m2 true 99 100 970,
     .m2 true 101 102 971, .m2 true 103 104 972, .m2 true 105 106 973, .m2 true 108 109 987, .m2
     true 110 111 988, .m2 true 112 113 989, .m2 true 114 115 990, .m2 true 117 118 1004, .m2
     true 119 120 1005, .m2 true 121 122 1006, .m2 true 123 124 1007, .m2 true 126 127 1021, .m2
     true 128 129 1022, .m2 true 130 131 1023, .m2 true 132 133 1024],
   [.fix false 82 [936], .fix false 84 [937], .fix false 86 [938], .fix false 88 [939], .fix
     false 91 [953], .fix false 93 [954], .fix false 95 [955], .fix false 97 [956], .fix false
     100 [970], .fix false 102 [971], .fix false 104 [972], .fix false 106 [973], .fix false 109
     [987], .fix false 111 [988], .fix false 113 [989], .fix false 115 [990], .fix false 118
     [1004], .fix false 120 [1005], .fix false 122 [1006], .fix false 124 [1007], .fix false 127
     [1021], .fix false 129 [1022], .fix false 131 [1023], .fix false 133 [1024]],
   [.m2 true 82 83 940, .m2 true 84 85 941, .m2 true 86 87 942, .m2 true 88 89 943, .m2 true 91
     92 957, .m2 true 93 94 958, .m2 true 95 96 959, .m2 true 97 98 960, .m2 true 100 101 974,
     .m2 true 102 103 975, .m2 true 104 105 976, .m2 true 106 107 977, .m2 true 109 110 991, .m2
     true 111 112 992, .m2 true 113 114 993, .m2 true 115 116 994, .m2 true 118 119 1008, .m2
     true 120 121 1009, .m2 true 122 123 1010, .m2 true 124 125 1011, .m2 true 127 128 1025, .m2
     true 129 130 1026, .m2 true 131 132 1027, .m2 true 133 134 1028],
   [.fix false 83 [940], .fix false 84 [940], .fix false 85 [940, 941], .fix false 86 [940,
     941], .fix false 87 [940, 941, 942], .fix false 88 [940, 941, 942], .fix false 89 [940,
     941, 942, 943], .fix false 92 [957], .fix false 93 [957], .fix false 94 [957, 958], .fix
     false 95 [957, 958], .fix false 96 [957, 958, 959], .fix false 97 [957, 958, 959], .fix
     false 98 [957, 958, 959, 960], .fix false 101 [974], .fix false 102 [974], .fix false 103
     [974, 975], .fix false 104 [974, 975], .fix false 105 [974, 975, 976], .fix false 106 [974,
     975, 976], .fix false 107 [974, 975, 976, 977], .fix false 110 [991], .fix false 111 [991],
     .fix false 112 [991, 992], .fix false 113 [991, 992], .fix false 114 [991, 992, 993], .fix
     false 115 [991, 992, 993], .fix false 116 [991, 992, 993, 994], .fix false 119 [1008], .fix
     false 120 [1008], .fix false 121 [1008, 1009], .fix false 122 [1008, 1009], .fix false 123
     [1008, 1009, 1010], .fix false 124 [1008, 1009, 1010], .fix false 125 [1008, 1009, 1010,
     1011], .fix false 128 [1025], .fix false 129 [1025], .fix false 130 [1025, 1026], .fix
     false 131 [1025, 1026], .fix false 132 [1025, 1026, 1027], .fix false 133 [1025, 1026,
     1027], .fix false 134 [1025, 1026, 1027, 1028]],
   [.cx 87 63, .cx 0 81, .cx 2 83, .cx 4 85, .cx 96 66, .cx 6 90, .cx 8 92, .cx 10 94, .cx 105
     69, .cx 12 99, .cx 14 101, .cx 16 103, .cx 114 72, .cx 18 108, .cx 20 110, .cx 22 112, .cx
     123 75, .cx 24 117, .cx 26 119, .cx 28 121, .cx 132 78, .cx 30 126, .cx 32 128, .cx 34 130],
   [.m1 true 87 944, .m1 false 81 945, .m1 false 82 946, .m1 false 83 947, .m1 false 84 948, .m1
     false 85 949, .m1 false 86 950, .m1 false 88 951, .m1 false 89 952, .m1 true 96 961, .m1
     false 90 962, .m1 false 91 963, .m1 false 92 964, .m1 false 93 965, .m1 false 94 966, .m1
     false 95 967, .m1 false 97 968, .m1 false 98 969, .m1 true 105 978, .m1 false 99 979, .m1
     false 100 980, .m1 false 101 981, .m1 false 102 982, .m1 false 103 983, .m1 false 104 984,
     .m1 false 106 985, .m1 false 107 986, .m1 true 114 995, .m1 false 108 996, .m1 false 109
     997, .m1 false 110 998, .m1 false 111 999, .m1 false 112 1000, .m1 false 113 1001, .m1
     false 115 1002, .m1 false 116 1003, .m1 true 123 1012, .m1 false 117 1013, .m1 false 118
     1014, .m1 false 119 1015, .m1 false 120 1016, .m1 false 121 1017, .m1 false 122 1018, .m1
     false 124 1019, .m1 false 125 1020, .m1 true 132 1029, .m1 false 126 1030, .m1 false 127
     1031, .m1 false 128 1032, .m1 false 129 1033, .m1 false 130 1034, .m1 false 131 1035, .m1
     false 133 1036, .m1 false 134 1037],
   [.fix true 63 [945, 946, 947, 948, 949, 950, 951, 952], .fix false 0 [944], .fix false 2
     [944], .fix false 4 [944], .fix true 66 [962, 963, 964, 965, 966, 967, 968, 969], .fix
     false 6 [961], .fix false 8 [961], .fix false 10 [961], .fix true 69 [979, 980, 981, 982,
     983, 984, 985, 986], .fix false 12 [978], .fix false 14 [978], .fix false 16 [978], .fix
     true 72 [996, 997, 998, 999, 1000, 1001, 1002, 1003], .fix false 18 [995], .fix false 20
     [995], .fix false 22 [995], .fix true 75 [1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020],
     .fix false 24 [1012], .fix false 26 [1012], .fix false 28 [1012], .fix true 78 [1030, 1031,
     1032, 1033, 1034, 1035, 1036, 1037], .fix false 30 [1029], .fix false 32 [1029], .fix false
     34 [1029]],
   [.prep false 81, .prep false 82, .prep false 83, .prep false 84, .prep false 85, .prep false
     86, .prep false 87, .prep false 88, .prep false 89, .prep false 90, .prep false 91, .prep
     false 92, .prep false 93, .prep false 94, .prep false 95, .prep false 96, .prep false 97,
     .prep false 98, .prep false 99, .prep false 100, .prep false 101, .prep false 102, .prep
     false 103, .prep false 104, .prep false 105, .prep false 106, .prep false 107, .prep false
     108, .prep false 109, .prep false 110, .prep false 111, .prep false 112, .prep false 113,
     .prep false 114, .prep false 115, .prep false 116, .prep false 117, .prep false 118, .prep
     false 119, .prep false 120, .prep false 121, .prep false 122, .prep false 123, .prep false
     124, .prep false 125, .prep false 126, .prep false 127, .prep false 128, .prep false 129,
     .prep false 130, .prep false 131, .prep false 132, .prep false 133, .prep false 134],
   [.m2 true 81 82 1038, .m2 true 83 84 1039, .m2 true 85 86 1040, .m2 true 87 88 1041, .m2 true
     90 91 1055, .m2 true 92 93 1056, .m2 true 94 95 1057, .m2 true 96 97 1058, .m2 true 99 100
     1072, .m2 true 101 102 1073, .m2 true 103 104 1074, .m2 true 105 106 1075, .m2 true 108 109
     1089, .m2 true 110 111 1090, .m2 true 112 113 1091, .m2 true 114 115 1092, .m2 true 117 118
     1106, .m2 true 119 120 1107, .m2 true 121 122 1108, .m2 true 123 124 1109, .m2 true 126 127
     1123, .m2 true 128 129 1124, .m2 true 130 131 1125, .m2 true 132 133 1126],
   [.fix false 82 [1038], .fix false 84 [1039], .fix false 86 [1040], .fix false 88 [1041], .fix
     false 91 [1055], .fix false 93 [1056], .fix false 95 [1057], .fix false 97 [1058], .fix
     false 100 [1072], .fix false 102 [1073], .fix false 104 [1074], .fix false 106 [1075], .fix
     false 109 [1089], .fix false 111 [1090], .fix false 113 [1091], .fix false 115 [1092], .fix
     false 118 [1106], .fix false 120 [1107], .fix false 122 [1108], .fix false 124 [1109], .fix
     false 127 [1123], .fix false 129 [1124], .fix false 131 [1125], .fix false 133 [1126]],
   [.m2 true 82 83 1042, .m2 true 84 85 1043, .m2 true 86 87 1044, .m2 true 88 89 1045, .m2 true
     91 92 1059, .m2 true 93 94 1060, .m2 true 95 96 1061, .m2 true 97 98 1062, .m2 true 100 101
     1076, .m2 true 102 103 1077, .m2 true 104 105 1078, .m2 true 106 107 1079, .m2 true 109 110
     1093, .m2 true 111 112 1094, .m2 true 113 114 1095, .m2 true 115 116 1096, .m2 true 118 119
     1110, .m2 true 120 121 1111, .m2 true 122 123 1112, .m2 true 124 125 1113, .m2 true 127 128
     1127, .m2 true 129 130 1128, .m2 true 131 132 1129, .m2 true 133 134 1130],
   [.fix false 83 [1042], .fix false 84 [1042], .fix false 85 [1042, 1043], .fix false 86 [1042,
     1043], .fix false 87 [1042, 1043, 1044], .fix false 88 [1042, 1043, 1044], .fix false 89
     [1042, 1043, 1044, 1045], .fix false 92 [1059], .fix false 93 [1059], .fix false 94 [1059,
     1060], .fix false 95 [1059, 1060], .fix false 96 [1059, 1060, 1061], .fix false 97 [1059,
     1060, 1061], .fix false 98 [1059, 1060, 1061, 1062], .fix false 101 [1076], .fix false 102
     [1076], .fix false 103 [1076, 1077], .fix false 104 [1076, 1077], .fix false 105 [1076,
     1077, 1078], .fix false 106 [1076, 1077, 1078], .fix false 107 [1076, 1077, 1078, 1079],
     .fix false 110 [1093], .fix false 111 [1093], .fix false 112 [1093, 1094], .fix false 113
     [1093, 1094], .fix false 114 [1093, 1094, 1095], .fix false 115 [1093, 1094, 1095], .fix
     false 116 [1093, 1094, 1095, 1096], .fix false 119 [1110], .fix false 120 [1110], .fix
     false 121 [1110, 1111], .fix false 122 [1110, 1111], .fix false 123 [1110, 1111, 1112],
     .fix false 124 [1110, 1111, 1112], .fix false 125 [1110, 1111, 1112, 1113], .fix false 128
     [1127], .fix false 129 [1127], .fix false 130 [1127, 1128], .fix false 131 [1127, 1128],
     .fix false 132 [1127, 1128, 1129], .fix false 133 [1127, 1128, 1129], .fix false 134 [1127,
     1128, 1129, 1130]],
   [.cx 88 64, .cx 1 82, .cx 2 83, .cx 5 86, .cx 97 67, .cx 7 91, .cx 8 92, .cx 11 95, .cx 106
     70, .cx 13 100, .cx 14 101, .cx 17 104, .cx 115 73, .cx 19 109, .cx 20 110, .cx 23 113, .cx
     124 76, .cx 25 118, .cx 26 119, .cx 29 122, .cx 133 79, .cx 31 127, .cx 32 128, .cx 35 131],
   [.m1 true 88 1046, .m1 false 81 1047, .m1 false 82 1048, .m1 false 83 1049, .m1 false 84
     1050, .m1 false 85 1051, .m1 false 86 1052, .m1 false 87 1053, .m1 false 89 1054, .m1 true
     97 1063, .m1 false 90 1064, .m1 false 91 1065, .m1 false 92 1066, .m1 false 93 1067, .m1
     false 94 1068, .m1 false 95 1069, .m1 false 96 1070, .m1 false 98 1071, .m1 true 106 1080,
     .m1 false 99 1081, .m1 false 100 1082, .m1 false 101 1083, .m1 false 102 1084, .m1 false
     103 1085, .m1 false 104 1086, .m1 false 105 1087, .m1 false 107 1088, .m1 true 115 1097,
     .m1 false 108 1098, .m1 false 109 1099, .m1 false 110 1100, .m1 false 111 1101, .m1 false
     112 1102, .m1 false 113 1103, .m1 false 114 1104, .m1 false 116 1105, .m1 true 124 1114,
     .m1 false 117 1115, .m1 false 118 1116, .m1 false 119 1117, .m1 false 120 1118, .m1 false
     121 1119, .m1 false 122 1120, .m1 false 123 1121, .m1 false 125 1122, .m1 true 133 1131,
     .m1 false 126 1132, .m1 false 127 1133, .m1 false 128 1134, .m1 false 129 1135, .m1 false
     130 1136, .m1 false 131 1137, .m1 false 132 1138, .m1 false 134 1139],
   [.fix true 64 [1047, 1048, 1049, 1050, 1051, 1052, 1053, 1054], .fix false 1 [1046], .fix
     false 2 [1046], .fix false 5 [1046], .fix true 67 [1064, 1065, 1066, 1067, 1068, 1069,
     1070, 1071], .fix false 7 [1063], .fix false 8 [1063], .fix false 11 [1063], .fix true 70
     [1081, 1082, 1083, 1084, 1085, 1086, 1087, 1088], .fix false 13 [1080], .fix false 14
     [1080], .fix false 17 [1080], .fix true 73 [1098, 1099, 1100, 1101, 1102, 1103, 1104,
     1105], .fix false 19 [1097], .fix false 20 [1097], .fix false 23 [1097], .fix true 76
     [1115, 1116, 1117, 1118, 1119, 1120, 1121, 1122], .fix false 25 [1114], .fix false 26
     [1114], .fix false 29 [1114], .fix true 79 [1132, 1133, 1134, 1135, 1136, 1137, 1138,
     1139], .fix false 31 [1131], .fix false 32 [1131], .fix false 35 [1131]],
   [.prep false 81, .prep false 82, .prep false 83, .prep false 84, .prep false 85, .prep false
     86, .prep false 87, .prep false 88, .prep false 89, .prep false 90, .prep false 91, .prep
     false 92, .prep false 93, .prep false 94, .prep false 95, .prep false 96, .prep false 97,
     .prep false 98, .prep false 99, .prep false 100, .prep false 101, .prep false 102, .prep
     false 103, .prep false 104, .prep false 105, .prep false 106, .prep false 107, .prep false
     108, .prep false 109, .prep false 110, .prep false 111, .prep false 112, .prep false 113,
     .prep false 114, .prep false 115, .prep false 116, .prep false 117, .prep false 118, .prep
     false 119, .prep false 120, .prep false 121, .prep false 122, .prep false 123, .prep false
     124, .prep false 125, .prep false 126, .prep false 127, .prep false 128, .prep false 129,
     .prep false 130, .prep false 131, .prep false 132, .prep false 133, .prep false 134]]

/-- Layers 140 to 147 of the circuit. -/
def prog7 : List (List Gate) :=
  [[.m2 true 81 82 1140, .m2 true 83 84 1141, .m2 true 85 86 1142, .m2 true 87 88 1143, .m2 true
     90 91 1157, .m2 true 92 93 1158, .m2 true 94 95 1159, .m2 true 96 97 1160, .m2 true 99 100
     1174, .m2 true 101 102 1175, .m2 true 103 104 1176, .m2 true 105 106 1177, .m2 true 108 109
     1191, .m2 true 110 111 1192, .m2 true 112 113 1193, .m2 true 114 115 1194, .m2 true 117 118
     1208, .m2 true 119 120 1209, .m2 true 121 122 1210, .m2 true 123 124 1211, .m2 true 126 127
     1225, .m2 true 128 129 1226, .m2 true 130 131 1227, .m2 true 132 133 1228],
   [.fix false 82 [1140], .fix false 84 [1141], .fix false 86 [1142], .fix false 88 [1143], .fix
     false 91 [1157], .fix false 93 [1158], .fix false 95 [1159], .fix false 97 [1160], .fix
     false 100 [1174], .fix false 102 [1175], .fix false 104 [1176], .fix false 106 [1177], .fix
     false 109 [1191], .fix false 111 [1192], .fix false 113 [1193], .fix false 115 [1194], .fix
     false 118 [1208], .fix false 120 [1209], .fix false 122 [1210], .fix false 124 [1211], .fix
     false 127 [1225], .fix false 129 [1226], .fix false 131 [1227], .fix false 133 [1228]],
   [.m2 true 82 83 1144, .m2 true 84 85 1145, .m2 true 86 87 1146, .m2 true 88 89 1147, .m2 true
     91 92 1161, .m2 true 93 94 1162, .m2 true 95 96 1163, .m2 true 97 98 1164, .m2 true 100 101
     1178, .m2 true 102 103 1179, .m2 true 104 105 1180, .m2 true 106 107 1181, .m2 true 109 110
     1195, .m2 true 111 112 1196, .m2 true 113 114 1197, .m2 true 115 116 1198, .m2 true 118 119
     1212, .m2 true 120 121 1213, .m2 true 122 123 1214, .m2 true 124 125 1215, .m2 true 127 128
     1229, .m2 true 129 130 1230, .m2 true 131 132 1231, .m2 true 133 134 1232],
   [.fix false 83 [1144], .fix false 84 [1144], .fix false 85 [1144, 1145], .fix false 86 [1144,
     1145], .fix false 87 [1144, 1145, 1146], .fix false 88 [1144, 1145, 1146], .fix false 89
     [1144, 1145, 1146, 1147], .fix false 92 [1161], .fix false 93 [1161], .fix false 94 [1161,
     1162], .fix false 95 [1161, 1162], .fix false 96 [1161, 1162, 1163], .fix false 97 [1161,
     1162, 1163], .fix false 98 [1161, 1162, 1163, 1164], .fix false 101 [1178], .fix false 102
     [1178], .fix false 103 [1178, 1179], .fix false 104 [1178, 1179], .fix false 105 [1178,
     1179, 1180], .fix false 106 [1178, 1179, 1180], .fix false 107 [1178, 1179, 1180, 1181],
     .fix false 110 [1195], .fix false 111 [1195], .fix false 112 [1195, 1196], .fix false 113
     [1195, 1196], .fix false 114 [1195, 1196, 1197], .fix false 115 [1195, 1196, 1197], .fix
     false 116 [1195, 1196, 1197, 1198], .fix false 119 [1212], .fix false 120 [1212], .fix
     false 121 [1212, 1213], .fix false 122 [1212, 1213], .fix false 123 [1212, 1213, 1214],
     .fix false 124 [1212, 1213, 1214], .fix false 125 [1212, 1213, 1214, 1215], .fix false 128
     [1229], .fix false 129 [1229], .fix false 130 [1229, 1230], .fix false 131 [1229, 1230],
     .fix false 132 [1229, 1230, 1231], .fix false 133 [1229, 1230, 1231], .fix false 134 [1229,
     1230, 1231, 1232]],
   [.cx 89 65, .cx 3 84, .cx 4 85, .cx 5 86, .cx 98 68, .cx 9 93, .cx 10 94, .cx 11 95, .cx 107
     71, .cx 15 102, .cx 16 103, .cx 17 104, .cx 116 74, .cx 21 111, .cx 22 112, .cx 23 113, .cx
     125 77, .cx 27 120, .cx 28 121, .cx 29 122, .cx 134 80, .cx 33 129, .cx 34 130, .cx 35 131],
   [.m1 true 89 1148, .m1 false 81 1149, .m1 false 82 1150, .m1 false 83 1151, .m1 false 84
     1152, .m1 false 85 1153, .m1 false 86 1154, .m1 false 87 1155, .m1 false 88 1156, .m1 true
     98 1165, .m1 false 90 1166, .m1 false 91 1167, .m1 false 92 1168, .m1 false 93 1169, .m1
     false 94 1170, .m1 false 95 1171, .m1 false 96 1172, .m1 false 97 1173, .m1 true 107 1182,
     .m1 false 99 1183, .m1 false 100 1184, .m1 false 101 1185, .m1 false 102 1186, .m1 false
     103 1187, .m1 false 104 1188, .m1 false 105 1189, .m1 false 106 1190, .m1 true 116 1199,
     .m1 false 108 1200, .m1 false 109 1201, .m1 false 110 1202, .m1 false 111 1203, .m1 false
     112 1204, .m1 false 113 1205, .m1 false 114 1206, .m1 false 115 1207, .m1 true 125 1216,
     .m1 false 117 1217, .m1 false 118 1218, .m1 false 119 1219, .m1 false 120 1220, .m1 false
     121 1221, .m1 false 122 1222, .m1 false 123 1223, .m1 false 124 1224, .m1 true 134 1233,
     .m1 false 126 1234, .m1 false 127 1235, .m1 false 128 1236, .m1 false 129 1237, .m1 false
     130 1238, .m1 false 131 1239, .m1 false 132 1240, .m1 false 133 1241],
   [.fix true 65 [1149, 1150, 1151, 1152, 1153, 1154, 1155, 1156], .fix false 3 [1148], .fix
     false 4 [1148], .fix false 5 [1148], .fix true 68 [1166, 1167, 1168, 1169, 1170, 1171,
     1172, 1173], .fix false 9 [1165], .fix false 10 [1165], .fix false 11 [1165], .fix true 71
     [1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190], .fix false 15 [1182], .fix false 16
     [1182], .fix false 17 [1182], .fix true 74 [1200, 1201, 1202, 1203, 1204, 1205, 1206,
     1207], .fix false 21 [1199], .fix false 22 [1199], .fix false 23 [1199], .fix true 77
     [1217, 1218, 1219, 1220, 1221, 1222, 1223, 1224], .fix false 27 [1216], .fix false 28
     [1216], .fix false 29 [1216], .fix true 80 [1234, 1235, 1236, 1237, 1238, 1239, 1240,
     1241], .fix false 33 [1233], .fix false 34 [1233], .fix false 35 [1233]],
   [.m1 false 63 1242, .m1 false 64 1243, .m1 false 65 1244, .m1 false 66 1245, .m1 false 67
     1246, .m1 false 68 1247, .m1 false 69 1248, .m1 false 70 1249, .m1 false 71 1250, .m1 false
     72 1251, .m1 false 73 1252, .m1 false 74 1253, .m1 false 75 1254, .m1 false 76 1255, .m1
     false 77 1256, .m1 false 78 1257, .m1 false 79 1258, .m1 false 80 1259]]

/-- The circuit. -/
def prog : List (List Gate) :=
  prog0 ++ prog1 ++ prog2 ++ prog3 ++ prog4 ++ prog5 ++ prog6 ++ prog7

/-- The archived matrices are those of the formula. -/
lemma checks : (∀ j : Fin (3 * 6 + 6 * 3), hgpKind 6 j = Nat.beq (hx.getD j 0) 0) ∧
    ∀ (j : Fin (3 * 6 + 6 * 3)) q, hgpRow 6 j q =
      vecOf (fun q => gridCoding6.enc (hgpPos 6 q)) (hx.getD j 0 ||| hz.getD j 0) q := by
  decide +kernel

lemma ranks : rankN 45 hz + rankN 45 gx = 45 ∧ rankN 45 hx + rankN 45 gz = 45 := by decide +kernel

lemma run : runCheck (gridE 6) 162 45 1260 27 (27 + (3 * 6 + 6 * 3)) hx hz regs gx gz prog = true := by
  decide +kernel

lemma counts : (prog.countP fun l => l.any Gate.isCx) = 18 ∧
    (prog.countP fun l => l.any Gate.isTwo) = 54 ∧ prog.length = 148 := by decide +kernel

/-- **The hypergraph product code `[[45,9]]` on the grid with attached qubits.** -/
theorem row (σ : Fin (3 * 6 + 6 * 3) → ZMod 2) :
    TableRow (attachedGrid 9) (hgpPos 6) (hgpS 6 σ) 45 9 162 7 11 18 54 148 := by
  have hs : ∀ i : Fin 45, ∃ q, gridCoding6.enc (hgpPos 6 q) = i := by decide +kernel
  have h := grid_row 6 (Or.inl rfl) (n := 45) gridCoding6 (by norm_num) (by decide +kernel)
    (fun i hi => hs ⟨i, hi⟩) gridE6 hx hz regs gx gz rfl rfl (by decide +kernel) checks.1 checks.2
    (by decide +kernel) ranks run hgp_six_indep.2 hgp_six_parameters.1 hgp_six_parameters.2.1 σ
  rw [counts.1, counts.2.1, counts.2.2] at h
  exact h

end C3.Grid45
