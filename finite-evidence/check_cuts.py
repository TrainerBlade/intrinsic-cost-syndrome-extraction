"""Compute both finite-code tables from their data-qubit cuts and binary matrices."""
from hashlib import sha256
import json
from pathlib import Path

import numpy as np
from numerics.chi_table import rank_bits

HERE = Path(__file__).resolve().parent
DATA = HERE / 'numerics' / 'data'
MITTEN = HERE / 'mitten'

def rows_bits(h):
    assert h.ndim == 2 and np.all((h == 0) | (h == 1))
    return [int.from_bytes(row, 'little') for row in np.packbits(h, axis=1, bitorder='little')]

def counts(matrices, mask):
    remote = listed = chi = 0
    for h in matrices:
        left, right = h[:,mask].sum(1), h[:,~mask].sum(1)
        remote += int(np.minimum(left,right).sum())
        listed += int(np.count_nonzero((left > 0) & (right > 0)))
        chi += rank_bits(rows_bits(h[:,mask])) + rank_bits(rows_bits(h[:,~mask])) - rank_bits(rows_bits(h))
    return remote, listed, chi

def check_ancilla_placements(code, matrices, mask):
    # Moving an ancilla across the cut exchanges the two remote incidence counts.
    expected_ties = {"surface-12": (5,6), "gross": (12,12),
                     "two-gross": (24,24), "mitten-150": (0,0)}
    ties = []
    for h in matrices:
        left = h[:,mask].sum(axis=1)
        right = h[:,~mask].sum(axis=1)
        ties.append(int(np.count_nonzero(left == right)))
        lower = np.minimum(left, right)
        for choose_left in (left > right, left >= right):
            assert np.array_equal(np.where(choose_left, right, left), lower)
        if code in ("gross","two-gross"):
            # One row per torus site in each sector; columns have two species.
            row_on_left = mask[:h.shape[0]]
            assert np.array_equal(np.where(row_on_left, right, left), lower)
    assert tuple(ties) == expected_ties[code], (code, ties)
    print(code, "equal-support rows X/Z", *ties)

def check_main():
    expected = {'surface-12': (22,11,11), 'gross': (144,72,60),
                'two-gross': (288,144,132), 'mitten-150': (360,120,60)}
    for code, target in expected.items():
        h = [np.load(DATA / f'{code}-H{s}.npy',allow_pickle=False) for s in 'xz']
        n = h[0].shape[1]
        q = np.arange(n)
        if code == 'surface-12':
            mask = q < 72
        elif code == 'mitten-150':
            mask = q >= 120
        else:
            width = 6 if code == 'gross' else 12
            mask = (q % (n//2)) // width < 6
        check_ancilla_placements(code, h, mask)
        observed = counts(h,mask)
        assert observed == target, (code, observed)
        print(code, observed)

def check_thumb():
    provenance = json.loads((MITTEN/'matrix-provenance.json').read_text())
    assert len(provenance['files']) == 16
    for entry in provenance['files']:
        assert sha256((MITTEN/entry['path']).read_bytes()).hexdigest() == entry['sha256']
    for folder in sorted((MITTEN/'processor_codes/mitten').iterdir()):
        h = [np.load(folder/f'H{s}.npy', allow_pickle=False) for s in 'xz']
        n = h[0].shape[1]
        g = n//5
        mask = np.arange(n) >= 4*g
        for matrix in h:
            assert matrix.shape == (2*g,5*g)
            assert np.all(matrix.sum(1)==9) and np.all(matrix[:,mask].sum(1)==3)
            assert [rank_bits(rows_bits(part)) for part in (matrix,matrix[:,mask],matrix[:,~mask])] == [2*g,g,2*g]
        actual = counts(h,mask)
        assert actual == (12*g,4*g,2*g)
        print('thumb', n, actual)

def check_finger_basis():
    # Verify the enumeration basis spans precisely the finger-supported row space.
    blocks = (MITTEN/'finger-150-bases.txt').read_text().split()
    it = iter(map(int,blocks))
    assert next(it) == 2
    for sector in 'xz':
        h = np.load(DATA/f'mitten-150-H{sector}.npy',allow_pickle=False)
        dimension = next(it)
        basis = [next(it) | (next(it)<<64) for _ in range(dimension)]
        assert dimension == rank_bits(basis) == 30
        assert all(v.bit_length()<=120 for v in basis)
        rows=rows_bits(h)
        assert rank_bits(rows+basis)==rank_bits(rows)
        assert rank_bits(rows)-rank_bits(rows_bits(h[:,120:])) == dimension
    assert list(it)==[]
    print('Both finger bases span the full supported row spaces.')

if __name__=='__main__':
    check_main()
    check_thumb()
    check_finger_basis()
