import C3.New.GridRow
/-!
# The hypergraph product code `[[58,16]]` on the grid with attached qubits

Data of `evidence/finite-evidence/circuits/published-circuit-study/results/hgp58-grid/`:

* `definition.json`, SHA-256
  `934690805b15ca0fd13436ea20c396d69ac814cf28e16a8a435944bdf52895e1`
* `physical-schedule.json`, SHA-256
  `b6b5690545b1bb9eff6f599feb92eb605b12f8ed9b1d7b0f88fc4d7ed607a8ec`

The circuit consists of 20 groups of eight layers and four layers for the check qubits.  Its parity
measurements have one register for each outcome, `regs` are the registers with the outcomes of the
checks, and the conditioned Pauli gates contain the lists of registers whose parity is the condition.
The numbering of the sites is `gridEnc 7`.
-/

namespace C3.Grid58

/-- The `X` checks. -/
def hx : List ℕ :=
  [0x2040010004001, 0x4080020008002, 0x6100040010004, 0x8200080020008, 0xa400100040010,
    0xc800200080020, 0xf000400100040, 0x10040800004080, 0x20081000008100, 0x30102000010200,
    0x40204000020400, 0x50408000040800, 0x60810000081000, 0x71020000102000, 0x80040810200000,
    0x100081020400000, 0x180102040800000, 0x200204081000000, 0x280408102000000, 0x300810204000000,
    0x381020408000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The `Z` checks. -/
def hz : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x2000000000055,
    0x4000000000066, 0x8000000000078, 0x10000000002a80, 0x20000000003300, 0x40000000003c00,
    0x12000000154000, 0x24000000198000, 0x480000001e0000, 0x8000000aa00000, 0x10000000cc00000,
    0x20000000f000000, 0x82000550000000, 0x104000660000000, 0x208000780000000, 0x9002a800000000,
    0x120033000000000, 0x24003c000000000, 0x93540000000000, 0x125980000000000, 0x249e00000000000]

/-- The products of `X` that commute with the checks. -/
def gx : List ℕ :=
  [0x3800600180001, 0x5400500140002, 0x6c003000c0004, 0x9c007001c0008, 0xa400100040010,
    0xc800200080020, 0xf000400100040, 0x11830000180080, 0x21428000140100, 0x30c180000c0200,
    0x41c380001c0400, 0x50408000040800, 0x60810000081000, 0x71020000102000, 0x184000, 0x148000,
    0xd0000, 0x1e0000, 0x81830600200000, 0x101428500400000, 0x180c18300800000, 0x201c38701000000,
    0x280408102000000, 0x300810204000000, 0x381020408000000, 0x610000000, 0x520000000,
    0x340000000, 0x780000000, 0x30800000000, 0x29000000000, 0x1a000000000, 0x3c000000000,
    0x1840000000000, 0x1480000000000, 0xd00000000000, 0x1e00000000000]

/-- The products of `Z` that commute with the checks. -/
def gz : List ℕ :=
  [0x352a000000001, 0x5932000000002, 0x102000000004, 0x9c38000000008, 0x408000000010,
    0x810000000020, 0x1020000000040, 0x11500540000080, 0x21900640000100, 0x100040000200,
    0x41c00700000400, 0x400100000800, 0x800200001000, 0x1000400002000, 0x1202a540004000,
    0x24032640008000, 0x2040010000, 0x48038700020000, 0x8100040000, 0x10200080000, 0x20400100000,
    0x8152a540200000, 0x101932640400000, 0x102040800000, 0x201c38701000000, 0x408102000000,
    0x810204000000, 0x1020408000000, 0x82000550000000, 0x104000660000000, 0x208000780000000,
    0x9002a800000000, 0x120033000000000, 0x24003c000000000, 0x93540000000000, 0x125980000000000,
    0x249e00000000000]

/-- The registers of the outcomes of the checks. -/
def regs : List ℕ :=
  [798, 799, 800, 801, 802, 803, 804, 805, 806, 807, 808, 809, 810, 811, 812, 813, 814, 815, 816,
    817, 818, 1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630,
    1631, 1632, 1633, 1634, 1635, 1636, 1637]

/-- Layers 0 to 19 of the circuit. -/
def prog0 : List (List Gate) :=
  [[.prep true 58, .prep true 59, .prep true 60, .prep true 61, .prep true 62, .prep true 63,
     .prep true 64, .prep true 65, .prep true 66, .prep true 67, .prep true 68, .prep true 69,
     .prep true 70, .prep true 71, .prep true 72, .prep true 73, .prep true 74, .prep true 75,
     .prep true 76, .prep true 77, .prep true 78],
   [.prep true 100, .prep true 110, .prep true 120, .prep true 130, .prep true 140, .prep true
     150, .prep true 160, .prep true 170, .prep true 180, .prep true 190, .prep true 101, .prep
     true 111, .prep true 121, .prep true 131, .prep true 141, .prep true 151, .prep true 161,
     .prep true 171, .prep true 181, .prep true 191, .prep true 102, .prep true 112, .prep true
     122, .prep true 132, .prep true 142, .prep true 152, .prep true 162, .prep true 172, .prep
     true 182, .prep true 192, .prep true 103, .prep true 113, .prep true 123, .prep true 133,
     .prep true 143, .prep true 153, .prep true 163, .prep true 173, .prep true 183, .prep true
     193, .prep true 104, .prep true 114, .prep true 124, .prep true 134, .prep true 144, .prep
     true 154, .prep true 164, .prep true 174, .prep true 184, .prep true 194, .prep true 105,
     .prep true 115, .prep true 125, .prep true 135, .prep true 145, .prep true 155, .prep true
     165, .prep true 175, .prep true 185, .prep true 195, .prep true 106, .prep true 116, .prep
     true 126, .prep true 136, .prep true 146, .prep true 156, .prep true 166, .prep true 176,
     .prep true 186, .prep true 196],
   [.m2 false 100 110 0, .m2 false 120 130 1, .m2 false 140 150 2, .m2 false 160 170 3, .m2
     false 180 190 4, .m2 false 101 111 19, .m2 false 121 131 20, .m2 false 141 151 21, .m2
     false 161 171 22, .m2 false 181 191 23, .m2 false 102 112 38, .m2 false 122 132 39, .m2
     false 142 152 40, .m2 false 162 172 41, .m2 false 182 192 42, .m2 false 103 113 57, .m2
     false 123 133 58, .m2 false 143 153 59, .m2 false 163 173 60, .m2 false 183 193 61, .m2
     false 104 114 76, .m2 false 124 134 77, .m2 false 144 154 78, .m2 false 164 174 79, .m2
     false 184 194 80, .m2 false 105 115 95, .m2 false 125 135 96, .m2 false 145 155 97, .m2
     false 165 175 98, .m2 false 185 195 99, .m2 false 106 116 114, .m2 false 126 136 115, .m2
     false 146 156 116, .m2 false 166 176 117, .m2 false 186 196 118],
   [.fix true 110 [0], .fix true 130 [1], .fix true 150 [2], .fix true 170 [3], .fix true 190
     [4], .fix true 111 [19], .fix true 131 [20], .fix true 151 [21], .fix true 171 [22], .fix
     true 191 [23], .fix true 112 [38], .fix true 132 [39], .fix true 152 [40], .fix true 172
     [41], .fix true 192 [42], .fix true 113 [57], .fix true 133 [58], .fix true 153 [59], .fix
     true 173 [60], .fix true 193 [61], .fix true 114 [76], .fix true 134 [77], .fix true 154
     [78], .fix true 174 [79], .fix true 194 [80], .fix true 115 [95], .fix true 135 [96], .fix
     true 155 [97], .fix true 175 [98], .fix true 195 [99], .fix true 116 [114], .fix true 136
     [115], .fix true 156 [116], .fix true 176 [117], .fix true 196 [118]],
   [.m2 false 110 120 5, .m2 false 130 140 6, .m2 false 150 160 7, .m2 false 170 180 8, .m2
     false 111 121 24, .m2 false 131 141 25, .m2 false 151 161 26, .m2 false 171 181 27, .m2
     false 112 122 43, .m2 false 132 142 44, .m2 false 152 162 45, .m2 false 172 182 46, .m2
     false 113 123 62, .m2 false 133 143 63, .m2 false 153 163 64, .m2 false 173 183 65, .m2
     false 114 124 81, .m2 false 134 144 82, .m2 false 154 164 83, .m2 false 174 184 84, .m2
     false 115 125 100, .m2 false 135 145 101, .m2 false 155 165 102, .m2 false 175 185 103, .m2
     false 116 126 119, .m2 false 136 146 120, .m2 false 156 166 121, .m2 false 176 186 122],
   [.fix true 120 [5], .fix true 130 [5], .fix true 140 [5, 6], .fix true 150 [5, 6], .fix true
     160 [5, 6, 7], .fix true 170 [5, 6, 7], .fix true 180 [5, 6, 7, 8], .fix true 190 [5, 6, 7,
     8], .fix true 121 [24], .fix true 131 [24], .fix true 141 [24, 25], .fix true 151 [24, 25],
     .fix true 161 [24, 25, 26], .fix true 171 [24, 25, 26], .fix true 181 [24, 25, 26, 27],
     .fix true 191 [24, 25, 26, 27], .fix true 122 [43], .fix true 132 [43], .fix true 142 [43,
     44], .fix true 152 [43, 44], .fix true 162 [43, 44, 45], .fix true 172 [43, 44, 45], .fix
     true 182 [43, 44, 45, 46], .fix true 192 [43, 44, 45, 46], .fix true 123 [62], .fix true
     133 [62], .fix true 143 [62, 63], .fix true 153 [62, 63], .fix true 163 [62, 63, 64], .fix
     true 173 [62, 63, 64], .fix true 183 [62, 63, 64, 65], .fix true 193 [62, 63, 64, 65], .fix
     true 124 [81], .fix true 134 [81], .fix true 144 [81, 82], .fix true 154 [81, 82], .fix
     true 164 [81, 82, 83], .fix true 174 [81, 82, 83], .fix true 184 [81, 82, 83, 84], .fix
     true 194 [81, 82, 83, 84], .fix true 125 [100], .fix true 135 [100], .fix true 145 [100,
     101], .fix true 155 [100, 101], .fix true 165 [100, 101, 102], .fix true 175 [100, 101,
     102], .fix true 185 [100, 101, 102, 103], .fix true 195 [100, 101, 102, 103], .fix true 126
     [119], .fix true 136 [119], .fix true 146 [119, 120], .fix true 156 [119, 120], .fix true
     166 [119, 120, 121], .fix true 176 [119, 120, 121], .fix true 186 [119, 120, 121, 122],
     .fix true 196 [119, 120, 121, 122]],
   [.cx 58 170, .cx 100 0, .cx 120 14, .cx 140 28, .cx 160 42, .cx 59 171, .cx 101 1, .cx 121
     15, .cx 141 29, .cx 161 43, .cx 60 172, .cx 102 2, .cx 122 16, .cx 142 30, .cx 162 44, .cx
     61 173, .cx 103 3, .cx 123 17, .cx 143 31, .cx 163 45, .cx 62 174, .cx 104 4, .cx 124 18,
     .cx 144 32, .cx 164 46, .cx 63 175, .cx 105 5, .cx 125 19, .cx 145 33, .cx 165 47, .cx 64
     176, .cx 106 6, .cx 126 20, .cx 146 34, .cx 166 48],
   [.m1 false 170 9, .m1 true 100 10, .m1 true 110 11, .m1 true 120 12, .m1 true 130 13, .m1
     true 140 14, .m1 true 150 15, .m1 true 160 16, .m1 true 180 17, .m1 true 190 18, .m1 false
     171 28, .m1 true 101 29, .m1 true 111 30, .m1 true 121 31, .m1 true 131 32, .m1 true 141
     33, .m1 true 151 34, .m1 true 161 35, .m1 true 181 36, .m1 true 191 37, .m1 false 172 47,
     .m1 true 102 48, .m1 true 112 49, .m1 true 122 50, .m1 true 132 51, .m1 true 142 52, .m1
     true 152 53, .m1 true 162 54, .m1 true 182 55, .m1 true 192 56, .m1 false 173 66, .m1 true
     103 67, .m1 true 113 68, .m1 true 123 69, .m1 true 133 70, .m1 true 143 71, .m1 true 153
     72, .m1 true 163 73, .m1 true 183 74, .m1 true 193 75, .m1 false 174 85, .m1 true 104 86,
     .m1 true 114 87, .m1 true 124 88, .m1 true 134 89, .m1 true 144 90, .m1 true 154 91, .m1
     true 164 92, .m1 true 184 93, .m1 true 194 94, .m1 false 175 104, .m1 true 105 105, .m1
     true 115 106, .m1 true 125 107, .m1 true 135 108, .m1 true 145 109, .m1 true 155 110, .m1
     true 165 111, .m1 true 185 112, .m1 true 195 113, .m1 false 176 123, .m1 true 106 124, .m1
     true 116 125, .m1 true 126 126, .m1 true 136 127, .m1 true 146 128, .m1 true 156 129, .m1
     true 166 130, .m1 true 186 131, .m1 true 196 132],
   [.fix false 58 [10, 11, 12, 13, 14, 15, 16, 17, 18], .fix true 0 [9], .fix true 14 [9], .fix
     true 28 [9], .fix true 42 [9], .fix false 59 [29, 30, 31, 32, 33, 34, 35, 36, 37], .fix
     true 1 [28], .fix true 15 [28], .fix true 29 [28], .fix true 43 [28], .fix false 60 [48,
     49, 50, 51, 52, 53, 54, 55, 56], .fix true 2 [47], .fix true 16 [47], .fix true 30 [47],
     .fix true 44 [47], .fix false 61 [67, 68, 69, 70, 71, 72, 73, 74, 75], .fix true 3 [66],
     .fix true 17 [66], .fix true 31 [66], .fix true 45 [66], .fix false 62 [86, 87, 88, 89, 90,
     91, 92, 93, 94], .fix true 4 [85], .fix true 18 [85], .fix true 32 [85], .fix true 46 [85],
     .fix false 63 [105, 106, 107, 108, 109, 110, 111, 112, 113], .fix true 5 [104], .fix true
     19 [104], .fix true 33 [104], .fix true 47 [104], .fix false 64 [124, 125, 126, 127, 128,
     129, 130, 131, 132], .fix true 6 [123], .fix true 20 [123], .fix true 34 [123], .fix true
     48 [123]],
   [.prep true 100, .prep true 110, .prep true 120, .prep true 130, .prep true 140, .prep true
     150, .prep true 160, .prep true 170, .prep true 180, .prep true 190, .prep true 101, .prep
     true 111, .prep true 121, .prep true 131, .prep true 141, .prep true 151, .prep true 161,
     .prep true 171, .prep true 181, .prep true 191, .prep true 102, .prep true 112, .prep true
     122, .prep true 132, .prep true 142, .prep true 152, .prep true 162, .prep true 172, .prep
     true 182, .prep true 192, .prep true 103, .prep true 113, .prep true 123, .prep true 133,
     .prep true 143, .prep true 153, .prep true 163, .prep true 173, .prep true 183, .prep true
     193, .prep true 104, .prep true 114, .prep true 124, .prep true 134, .prep true 144, .prep
     true 154, .prep true 164, .prep true 174, .prep true 184, .prep true 194, .prep true 105,
     .prep true 115, .prep true 125, .prep true 135, .prep true 145, .prep true 155, .prep true
     165, .prep true 175, .prep true 185, .prep true 195, .prep true 106, .prep true 116, .prep
     true 126, .prep true 136, .prep true 146, .prep true 156, .prep true 166, .prep true 176,
     .prep true 186, .prep true 196],
   [.m2 false 100 110 133, .m2 false 120 130 134, .m2 false 140 150 135, .m2 false 160 170 136,
     .m2 false 180 190 137, .m2 false 101 111 152, .m2 false 121 131 153, .m2 false 141 151 154,
     .m2 false 161 171 155, .m2 false 181 191 156, .m2 false 102 112 171, .m2 false 122 132 172,
     .m2 false 142 152 173, .m2 false 162 172 174, .m2 false 182 192 175, .m2 false 103 113 190,
     .m2 false 123 133 191, .m2 false 143 153 192, .m2 false 163 173 193, .m2 false 183 193 194,
     .m2 false 104 114 209, .m2 false 124 134 210, .m2 false 144 154 211, .m2 false 164 174 212,
     .m2 false 184 194 213, .m2 false 105 115 228, .m2 false 125 135 229, .m2 false 145 155 230,
     .m2 false 165 175 231, .m2 false 185 195 232, .m2 false 106 116 247, .m2 false 126 136 248,
     .m2 false 146 156 249, .m2 false 166 176 250, .m2 false 186 196 251],
   [.fix true 110 [133], .fix true 130 [134], .fix true 150 [135], .fix true 170 [136], .fix
     true 190 [137], .fix true 111 [152], .fix true 131 [153], .fix true 151 [154], .fix true
     171 [155], .fix true 191 [156], .fix true 112 [171], .fix true 132 [172], .fix true 152
     [173], .fix true 172 [174], .fix true 192 [175], .fix true 113 [190], .fix true 133 [191],
     .fix true 153 [192], .fix true 173 [193], .fix true 193 [194], .fix true 114 [209], .fix
     true 134 [210], .fix true 154 [211], .fix true 174 [212], .fix true 194 [213], .fix true
     115 [228], .fix true 135 [229], .fix true 155 [230], .fix true 175 [231], .fix true 195
     [232], .fix true 116 [247], .fix true 136 [248], .fix true 156 [249], .fix true 176 [250],
     .fix true 196 [251]],
   [.m2 false 110 120 138, .m2 false 130 140 139, .m2 false 150 160 140, .m2 false 170 180 141,
     .m2 false 111 121 157, .m2 false 131 141 158, .m2 false 151 161 159, .m2 false 171 181 160,
     .m2 false 112 122 176, .m2 false 132 142 177, .m2 false 152 162 178, .m2 false 172 182 179,
     .m2 false 113 123 195, .m2 false 133 143 196, .m2 false 153 163 197, .m2 false 173 183 198,
     .m2 false 114 124 214, .m2 false 134 144 215, .m2 false 154 164 216, .m2 false 174 184 217,
     .m2 false 115 125 233, .m2 false 135 145 234, .m2 false 155 165 235, .m2 false 175 185 236,
     .m2 false 116 126 252, .m2 false 136 146 253, .m2 false 156 166 254, .m2 false 176 186 255],
   [.fix true 120 [138], .fix true 130 [138], .fix true 140 [138, 139], .fix true 150 [138,
     139], .fix true 160 [138, 139, 140], .fix true 170 [138, 139, 140], .fix true 180 [138,
     139, 140, 141], .fix true 190 [138, 139, 140, 141], .fix true 121 [157], .fix true 131
     [157], .fix true 141 [157, 158], .fix true 151 [157, 158], .fix true 161 [157, 158, 159],
     .fix true 171 [157, 158, 159], .fix true 181 [157, 158, 159, 160], .fix true 191 [157, 158,
     159, 160], .fix true 122 [176], .fix true 132 [176], .fix true 142 [176, 177], .fix true
     152 [176, 177], .fix true 162 [176, 177, 178], .fix true 172 [176, 177, 178], .fix true 182
     [176, 177, 178, 179], .fix true 192 [176, 177, 178, 179], .fix true 123 [195], .fix true
     133 [195], .fix true 143 [195, 196], .fix true 153 [195, 196], .fix true 163 [195, 196,
     197], .fix true 173 [195, 196, 197], .fix true 183 [195, 196, 197, 198], .fix true 193
     [195, 196, 197, 198], .fix true 124 [214], .fix true 134 [214], .fix true 144 [214, 215],
     .fix true 154 [214, 215], .fix true 164 [214, 215, 216], .fix true 174 [214, 215, 216],
     .fix true 184 [214, 215, 216, 217], .fix true 194 [214, 215, 216, 217], .fix true 125
     [233], .fix true 135 [233], .fix true 145 [233, 234], .fix true 155 [233, 234], .fix true
     165 [233, 234, 235], .fix true 175 [233, 234, 235], .fix true 185 [233, 234, 235, 236],
     .fix true 195 [233, 234, 235, 236], .fix true 126 [252], .fix true 136 [252], .fix true 146
     [252, 253], .fix true 156 [252, 253], .fix true 166 [252, 253, 254], .fix true 176 [252,
     253, 254], .fix true 186 [252, 253, 254, 255], .fix true 196 [252, 253, 254, 255]],
   [.cx 65 180, .cx 110 7, .cx 120 14, .cx 150 35, .cx 160 42, .cx 66 181, .cx 111 8, .cx 121
     15, .cx 151 36, .cx 161 43, .cx 67 182, .cx 112 9, .cx 122 16, .cx 152 37, .cx 162 44, .cx
     68 183, .cx 113 10, .cx 123 17, .cx 153 38, .cx 163 45, .cx 69 184, .cx 114 11, .cx 124 18,
     .cx 154 39, .cx 164 46, .cx 70 185, .cx 115 12, .cx 125 19, .cx 155 40, .cx 165 47, .cx 71
     186, .cx 116 13, .cx 126 20, .cx 156 41, .cx 166 48],
   [.m1 false 180 142, .m1 true 100 143, .m1 true 110 144, .m1 true 120 145, .m1 true 130 146,
     .m1 true 140 147, .m1 true 150 148, .m1 true 160 149, .m1 true 170 150, .m1 true 190 151,
     .m1 false 181 161, .m1 true 101 162, .m1 true 111 163, .m1 true 121 164, .m1 true 131 165,
     .m1 true 141 166, .m1 true 151 167, .m1 true 161 168, .m1 true 171 169, .m1 true 191 170,
     .m1 false 182 180, .m1 true 102 181, .m1 true 112 182, .m1 true 122 183, .m1 true 132 184,
     .m1 true 142 185, .m1 true 152 186, .m1 true 162 187, .m1 true 172 188, .m1 true 192 189,
     .m1 false 183 199, .m1 true 103 200, .m1 true 113 201, .m1 true 123 202, .m1 true 133 203,
     .m1 true 143 204, .m1 true 153 205, .m1 true 163 206, .m1 true 173 207, .m1 true 193 208,
     .m1 false 184 218, .m1 true 104 219, .m1 true 114 220, .m1 true 124 221, .m1 true 134 222,
     .m1 true 144 223, .m1 true 154 224, .m1 true 164 225, .m1 true 174 226, .m1 true 194 227,
     .m1 false 185 237, .m1 true 105 238, .m1 true 115 239, .m1 true 125 240, .m1 true 135 241,
     .m1 true 145 242, .m1 true 155 243, .m1 true 165 244, .m1 true 175 245, .m1 true 195 246,
     .m1 false 186 256, .m1 true 106 257, .m1 true 116 258, .m1 true 126 259, .m1 true 136 260,
     .m1 true 146 261, .m1 true 156 262, .m1 true 166 263, .m1 true 176 264, .m1 true 196 265],
   [.fix false 65 [143, 144, 145, 146, 147, 148, 149, 150, 151], .fix true 7 [142], .fix true 14
     [142], .fix true 35 [142], .fix true 42 [142], .fix false 66 [162, 163, 164, 165, 166, 167,
     168, 169, 170], .fix true 8 [161], .fix true 15 [161], .fix true 36 [161], .fix true 43
     [161], .fix false 67 [181, 182, 183, 184, 185, 186, 187, 188, 189], .fix true 9 [180], .fix
     true 16 [180], .fix true 37 [180], .fix true 44 [180], .fix false 68 [200, 201, 202, 203,
     204, 205, 206, 207, 208], .fix true 10 [199], .fix true 17 [199], .fix true 38 [199], .fix
     true 45 [199], .fix false 69 [219, 220, 221, 222, 223, 224, 225, 226, 227], .fix true 11
     [218], .fix true 18 [218], .fix true 39 [218], .fix true 46 [218], .fix false 70 [238, 239,
     240, 241, 242, 243, 244, 245, 246], .fix true 12 [237], .fix true 19 [237], .fix true 40
     [237], .fix true 47 [237], .fix false 71 [257, 258, 259, 260, 261, 262, 263, 264, 265],
     .fix true 13 [256], .fix true 20 [256], .fix true 41 [256], .fix true 48 [256]],
   [.prep true 100, .prep true 110, .prep true 120, .prep true 130, .prep true 140, .prep true
     150, .prep true 160, .prep true 170, .prep true 180, .prep true 190, .prep true 101, .prep
     true 111, .prep true 121, .prep true 131, .prep true 141, .prep true 151, .prep true 161,
     .prep true 171, .prep true 181, .prep true 191, .prep true 102, .prep true 112, .prep true
     122, .prep true 132, .prep true 142, .prep true 152, .prep true 162, .prep true 172, .prep
     true 182, .prep true 192, .prep true 103, .prep true 113, .prep true 123, .prep true 133,
     .prep true 143, .prep true 153, .prep true 163, .prep true 173, .prep true 183, .prep true
     193, .prep true 104, .prep true 114, .prep true 124, .prep true 134, .prep true 144, .prep
     true 154, .prep true 164, .prep true 174, .prep true 184, .prep true 194, .prep true 105,
     .prep true 115, .prep true 125, .prep true 135, .prep true 145, .prep true 155, .prep true
     165, .prep true 175, .prep true 185, .prep true 195, .prep true 106, .prep true 116, .prep
     true 126, .prep true 136, .prep true 146, .prep true 156, .prep true 166, .prep true 176,
     .prep true 186, .prep true 196],
   [.m2 false 100 110 266, .m2 false 120 130 267, .m2 false 140 150 268, .m2 false 160 170 269,
     .m2 false 180 190 270, .m2 false 101 111 285, .m2 false 121 131 286, .m2 false 141 151 287,
     .m2 false 161 171 288, .m2 false 181 191 289, .m2 false 102 112 304, .m2 false 122 132 305,
     .m2 false 142 152 306, .m2 false 162 172 307, .m2 false 182 192 308, .m2 false 103 113 323,
     .m2 false 123 133 324, .m2 false 143 153 325, .m2 false 163 173 326, .m2 false 183 193 327,
     .m2 false 104 114 342, .m2 false 124 134 343, .m2 false 144 154 344, .m2 false 164 174 345,
     .m2 false 184 194 346, .m2 false 105 115 361, .m2 false 125 135 362, .m2 false 145 155 363,
     .m2 false 165 175 364, .m2 false 185 195 365, .m2 false 106 116 380, .m2 false 126 136 381,
     .m2 false 146 156 382, .m2 false 166 176 383, .m2 false 186 196 384],
   [.fix true 110 [266], .fix true 130 [267], .fix true 150 [268], .fix true 170 [269], .fix
     true 190 [270], .fix true 111 [285], .fix true 131 [286], .fix true 151 [287], .fix true
     171 [288], .fix true 191 [289], .fix true 112 [304], .fix true 132 [305], .fix true 152
     [306], .fix true 172 [307], .fix true 192 [308], .fix true 113 [323], .fix true 133 [324],
     .fix true 153 [325], .fix true 173 [326], .fix true 193 [327], .fix true 114 [342], .fix
     true 134 [343], .fix true 154 [344], .fix true 174 [345], .fix true 194 [346], .fix true
     115 [361], .fix true 135 [362], .fix true 155 [363], .fix true 175 [364], .fix true 195
     [365], .fix true 116 [380], .fix true 136 [381], .fix true 156 [382], .fix true 176 [383],
     .fix true 196 [384]]]

/-- Layers 20 to 39 of the circuit. -/
def prog1 : List (List Gate) :=
  [[.m2 false 110 120 271, .m2 false 130 140 272, .m2 false 150 160 273, .m2 false 170 180 274,
     .m2 false 111 121 290, .m2 false 131 141 291, .m2 false 151 161 292, .m2 false 171 181 293,
     .m2 false 112 122 309, .m2 false 132 142 310, .m2 false 152 162 311, .m2 false 172 182 312,
     .m2 false 113 123 328, .m2 false 133 143 329, .m2 false 153 163 330, .m2 false 173 183 331,
     .m2 false 114 124 347, .m2 false 134 144 348, .m2 false 154 164 349, .m2 false 174 184 350,
     .m2 false 115 125 366, .m2 false 135 145 367, .m2 false 155 165 368, .m2 false 175 185 369,
     .m2 false 116 126 385, .m2 false 136 146 386, .m2 false 156 166 387, .m2 false 176 186 388],
   [.fix true 120 [271], .fix true 130 [271], .fix true 140 [271, 272], .fix true 150 [271,
     272], .fix true 160 [271, 272, 273], .fix true 170 [271, 272, 273], .fix true 180 [271,
     272, 273, 274], .fix true 190 [271, 272, 273, 274], .fix true 121 [290], .fix true 131
     [290], .fix true 141 [290, 291], .fix true 151 [290, 291], .fix true 161 [290, 291, 292],
     .fix true 171 [290, 291, 292], .fix true 181 [290, 291, 292, 293], .fix true 191 [290, 291,
     292, 293], .fix true 122 [309], .fix true 132 [309], .fix true 142 [309, 310], .fix true
     152 [309, 310], .fix true 162 [309, 310, 311], .fix true 172 [309, 310, 311], .fix true 182
     [309, 310, 311, 312], .fix true 192 [309, 310, 311, 312], .fix true 123 [328], .fix true
     133 [328], .fix true 143 [328, 329], .fix true 153 [328, 329], .fix true 163 [328, 329,
     330], .fix true 173 [328, 329, 330], .fix true 183 [328, 329, 330, 331], .fix true 193
     [328, 329, 330, 331], .fix true 124 [347], .fix true 134 [347], .fix true 144 [347, 348],
     .fix true 154 [347, 348], .fix true 164 [347, 348, 349], .fix true 174 [347, 348, 349],
     .fix true 184 [347, 348, 349, 350], .fix true 194 [347, 348, 349, 350], .fix true 125
     [366], .fix true 135 [366], .fix true 145 [366, 367], .fix true 155 [366, 367], .fix true
     165 [366, 367, 368], .fix true 175 [366, 367, 368], .fix true 185 [366, 367, 368, 369],
     .fix true 195 [366, 367, 368, 369], .fix true 126 [385], .fix true 136 [385], .fix true 146
     [385, 386], .fix true 156 [385, 386], .fix true 166 [385, 386, 387], .fix true 176 [385,
     386, 387], .fix true 186 [385, 386, 387, 388], .fix true 196 [385, 386, 387, 388]],
   [.cx 72 190, .cx 130 21, .cx 140 28, .cx 150 35, .cx 160 42, .cx 73 191, .cx 131 22, .cx 141
     29, .cx 151 36, .cx 161 43, .cx 74 192, .cx 132 23, .cx 142 30, .cx 152 37, .cx 162 44, .cx
     75 193, .cx 133 24, .cx 143 31, .cx 153 38, .cx 163 45, .cx 76 194, .cx 134 25, .cx 144 32,
     .cx 154 39, .cx 164 46, .cx 77 195, .cx 135 26, .cx 145 33, .cx 155 40, .cx 165 47, .cx 78
     196, .cx 136 27, .cx 146 34, .cx 156 41, .cx 166 48],
   [.m1 false 190 275, .m1 true 100 276, .m1 true 110 277, .m1 true 120 278, .m1 true 130 279,
     .m1 true 140 280, .m1 true 150 281, .m1 true 160 282, .m1 true 170 283, .m1 true 180 284,
     .m1 false 191 294, .m1 true 101 295, .m1 true 111 296, .m1 true 121 297, .m1 true 131 298,
     .m1 true 141 299, .m1 true 151 300, .m1 true 161 301, .m1 true 171 302, .m1 true 181 303,
     .m1 false 192 313, .m1 true 102 314, .m1 true 112 315, .m1 true 122 316, .m1 true 132 317,
     .m1 true 142 318, .m1 true 152 319, .m1 true 162 320, .m1 true 172 321, .m1 true 182 322,
     .m1 false 193 332, .m1 true 103 333, .m1 true 113 334, .m1 true 123 335, .m1 true 133 336,
     .m1 true 143 337, .m1 true 153 338, .m1 true 163 339, .m1 true 173 340, .m1 true 183 341,
     .m1 false 194 351, .m1 true 104 352, .m1 true 114 353, .m1 true 124 354, .m1 true 134 355,
     .m1 true 144 356, .m1 true 154 357, .m1 true 164 358, .m1 true 174 359, .m1 true 184 360,
     .m1 false 195 370, .m1 true 105 371, .m1 true 115 372, .m1 true 125 373, .m1 true 135 374,
     .m1 true 145 375, .m1 true 155 376, .m1 true 165 377, .m1 true 175 378, .m1 true 185 379,
     .m1 false 196 389, .m1 true 106 390, .m1 true 116 391, .m1 true 126 392, .m1 true 136 393,
     .m1 true 146 394, .m1 true 156 395, .m1 true 166 396, .m1 true 176 397, .m1 true 186 398],
   [.fix false 72 [276, 277, 278, 279, 280, 281, 282, 283, 284], .fix true 21 [275], .fix true
     28 [275], .fix true 35 [275], .fix true 42 [275], .fix false 73 [295, 296, 297, 298, 299,
     300, 301, 302, 303], .fix true 22 [294], .fix true 29 [294], .fix true 36 [294], .fix true
     43 [294], .fix false 74 [314, 315, 316, 317, 318, 319, 320, 321, 322], .fix true 23 [313],
     .fix true 30 [313], .fix true 37 [313], .fix true 44 [313], .fix false 75 [333, 334, 335,
     336, 337, 338, 339, 340, 341], .fix true 24 [332], .fix true 31 [332], .fix true 38 [332],
     .fix true 45 [332], .fix false 76 [352, 353, 354, 355, 356, 357, 358, 359, 360], .fix true
     25 [351], .fix true 32 [351], .fix true 39 [351], .fix true 46 [351], .fix false 77 [371,
     372, 373, 374, 375, 376, 377, 378, 379], .fix true 26 [370], .fix true 33 [370], .fix true
     40 [370], .fix true 47 [370], .fix false 78 [390, 391, 392, 393, 394, 395, 396, 397, 398],
     .fix true 27 [389], .fix true 34 [389], .fix true 41 [389], .fix true 48 [389]],
   [.prep true 170, .prep true 171, .prep true 172, .prep true 173, .prep true 174, .prep true
     175, .prep true 176, .prep true 177, .prep true 178, .prep true 179, .prep true 180, .prep
     true 181, .prep true 182, .prep true 183, .prep true 184, .prep true 185, .prep true 186,
     .prep true 187, .prep true 188, .prep true 189, .prep true 190, .prep true 191, .prep true
     192, .prep true 193, .prep true 194, .prep true 195, .prep true 196, .prep true 197, .prep
     true 198, .prep true 199],
   [.m2 false 170 171 399, .m2 false 172 173 400, .m2 false 174 175 401, .m2 false 176 177 402,
     .m2 false 178 179 403, .m2 false 180 181 418, .m2 false 182 183 419, .m2 false 184 185 420,
     .m2 false 186 187 421, .m2 false 188 189 422, .m2 false 190 191 437, .m2 false 192 193 438,
     .m2 false 194 195 439, .m2 false 196 197 440, .m2 false 198 199 441],
   [.fix true 171 [399], .fix true 173 [400], .fix true 175 [401], .fix true 177 [402], .fix
     true 179 [403], .fix true 181 [418], .fix true 183 [419], .fix true 185 [420], .fix true
     187 [421], .fix true 189 [422], .fix true 191 [437], .fix true 193 [438], .fix true 195
     [439], .fix true 197 [440], .fix true 199 [441]],
   [.m2 false 171 172 404, .m2 false 173 174 405, .m2 false 175 176 406, .m2 false 177 178 407,
     .m2 false 181 182 423, .m2 false 183 184 424, .m2 false 185 186 425, .m2 false 187 188 426,
     .m2 false 191 192 442, .m2 false 193 194 443, .m2 false 195 196 444, .m2 false 197 198 445],
   [.fix true 172 [404], .fix true 173 [404], .fix true 174 [404, 405], .fix true 175 [404,
     405], .fix true 176 [404, 405, 406], .fix true 177 [404, 405, 406], .fix true 178 [404,
     405, 406, 407], .fix true 179 [404, 405, 406, 407], .fix true 182 [423], .fix true 183
     [423], .fix true 184 [423, 424], .fix true 185 [423, 424], .fix true 186 [423, 424, 425],
     .fix true 187 [423, 424, 425], .fix true 188 [423, 424, 425, 426], .fix true 189 [423, 424,
     425, 426], .fix true 192 [442], .fix true 193 [442], .fix true 194 [442, 443], .fix true
     195 [442, 443], .fix true 196 [442, 443, 444], .fix true 197 [442, 443, 444], .fix true 198
     [442, 443, 444, 445], .fix true 199 [442, 443, 444, 445]],
   [.cx 58 170, .cx 177 49, .cx 65 180, .cx 187 52, .cx 72 190, .cx 197 55],
   [.m1 false 170 408, .m1 true 171 409, .m1 true 172 410, .m1 true 173 411, .m1 true 174 412,
     .m1 true 175 413, .m1 true 176 414, .m1 true 177 415, .m1 true 178 416, .m1 true 179 417,
     .m1 false 180 427, .m1 true 181 428, .m1 true 182 429, .m1 true 183 430, .m1 true 184 431,
     .m1 true 185 432, .m1 true 186 433, .m1 true 187 434, .m1 true 188 435, .m1 true 189 436,
     .m1 false 190 446, .m1 true 191 447, .m1 true 192 448, .m1 true 193 449, .m1 true 194 450,
     .m1 true 195 451, .m1 true 196 452, .m1 true 197 453, .m1 true 198 454, .m1 true 199 455],
   [.fix false 58 [409, 410, 411, 412, 413, 414, 415, 416, 417], .fix true 49 [408], .fix false
     65 [428, 429, 430, 431, 432, 433, 434, 435, 436], .fix true 52 [427], .fix false 72 [447,
     448, 449, 450, 451, 452, 453, 454, 455], .fix true 55 [446]],
   [.prep true 170, .prep true 171, .prep true 172, .prep true 173, .prep true 174, .prep true
     175, .prep true 176, .prep true 177, .prep true 178, .prep true 179, .prep true 180, .prep
     true 181, .prep true 182, .prep true 183, .prep true 184, .prep true 185, .prep true 186,
     .prep true 187, .prep true 188, .prep true 189, .prep true 190, .prep true 191, .prep true
     192, .prep true 193, .prep true 194, .prep true 195, .prep true 196, .prep true 197, .prep
     true 198, .prep true 199],
   [.m2 false 170 171 456, .m2 false 172 173 457, .m2 false 174 175 458, .m2 false 176 177 459,
     .m2 false 178 179 460, .m2 false 180 181 475, .m2 false 182 183 476, .m2 false 184 185 477,
     .m2 false 186 187 478, .m2 false 188 189 479, .m2 false 190 191 494, .m2 false 192 193 495,
     .m2 false 194 195 496, .m2 false 196 197 497, .m2 false 198 199 498],
   [.fix true 171 [456], .fix true 173 [457], .fix true 175 [458], .fix true 177 [459], .fix
     true 179 [460], .fix true 181 [475], .fix true 183 [476], .fix true 185 [477], .fix true
     187 [478], .fix true 189 [479], .fix true 191 [494], .fix true 193 [495], .fix true 195
     [496], .fix true 197 [497], .fix true 199 [498]],
   [.m2 false 171 172 461, .m2 false 173 174 462, .m2 false 175 176 463, .m2 false 177 178 464,
     .m2 false 181 182 480, .m2 false 183 184 481, .m2 false 185 186 482, .m2 false 187 188 483,
     .m2 false 191 192 499, .m2 false 193 194 500, .m2 false 195 196 501, .m2 false 197 198 502],
   [.fix true 172 [461], .fix true 173 [461], .fix true 174 [461, 462], .fix true 175 [461,
     462], .fix true 176 [461, 462, 463], .fix true 177 [461, 462, 463], .fix true 178 [461,
     462, 463, 464], .fix true 179 [461, 462, 463, 464], .fix true 182 [480], .fix true 183
     [480], .fix true 184 [480, 481], .fix true 185 [480, 481], .fix true 186 [480, 481, 482],
     .fix true 187 [480, 481, 482], .fix true 188 [480, 481, 482, 483], .fix true 189 [480, 481,
     482, 483], .fix true 192 [499], .fix true 193 [499], .fix true 194 [499, 500], .fix true
     195 [499, 500], .fix true 196 [499, 500, 501], .fix true 197 [499, 500, 501], .fix true 198
     [499, 500, 501, 502], .fix true 199 [499, 500, 501, 502]],
   [.cx 59 171, .cx 178 50, .cx 66 181, .cx 188 53, .cx 73 191, .cx 198 56],
   [.m1 false 171 465, .m1 true 170 466, .m1 true 172 467, .m1 true 173 468, .m1 true 174 469,
     .m1 true 175 470, .m1 true 176 471, .m1 true 177 472, .m1 true 178 473, .m1 true 179 474,
     .m1 false 181 484, .m1 true 180 485, .m1 true 182 486, .m1 true 183 487, .m1 true 184 488,
     .m1 true 185 489, .m1 true 186 490, .m1 true 187 491, .m1 true 188 492, .m1 true 189 493,
     .m1 false 191 503, .m1 true 190 504, .m1 true 192 505, .m1 true 193 506, .m1 true 194 507,
     .m1 true 195 508, .m1 true 196 509, .m1 true 197 510, .m1 true 198 511, .m1 true 199 512]]

/-- Layers 40 to 59 of the circuit. -/
def prog2 : List (List Gate) :=
  [[.fix false 59 [466, 467, 468, 469, 470, 471, 472, 473, 474], .fix true 50 [465], .fix false
     66 [485, 486, 487, 488, 489, 490, 491, 492, 493], .fix true 53 [484], .fix false 73 [504,
     505, 506, 507, 508, 509, 510, 511, 512], .fix true 56 [503]],
   [.prep true 170, .prep true 171, .prep true 172, .prep true 173, .prep true 174, .prep true
     175, .prep true 176, .prep true 177, .prep true 178, .prep true 179, .prep true 180, .prep
     true 181, .prep true 182, .prep true 183, .prep true 184, .prep true 185, .prep true 186,
     .prep true 187, .prep true 188, .prep true 189, .prep true 190, .prep true 191, .prep true
     192, .prep true 193, .prep true 194, .prep true 195, .prep true 196, .prep true 197, .prep
     true 198, .prep true 199],
   [.m2 false 170 171 513, .m2 false 172 173 514, .m2 false 174 175 515, .m2 false 176 177 516,
     .m2 false 178 179 517, .m2 false 180 181 532, .m2 false 182 183 533, .m2 false 184 185 534,
     .m2 false 186 187 535, .m2 false 188 189 536, .m2 false 190 191 551, .m2 false 192 193 552,
     .m2 false 194 195 553, .m2 false 196 197 554, .m2 false 198 199 555],
   [.fix true 171 [513], .fix true 173 [514], .fix true 175 [515], .fix true 177 [516], .fix
     true 179 [517], .fix true 181 [532], .fix true 183 [533], .fix true 185 [534], .fix true
     187 [535], .fix true 189 [536], .fix true 191 [551], .fix true 193 [552], .fix true 195
     [553], .fix true 197 [554], .fix true 199 [555]],
   [.m2 false 171 172 518, .m2 false 173 174 519, .m2 false 175 176 520, .m2 false 177 178 521,
     .m2 false 181 182 537, .m2 false 183 184 538, .m2 false 185 186 539, .m2 false 187 188 540,
     .m2 false 191 192 556, .m2 false 193 194 557, .m2 false 195 196 558, .m2 false 197 198 559],
   [.fix true 172 [518], .fix true 173 [518], .fix true 174 [518, 519], .fix true 175 [518,
     519], .fix true 176 [518, 519, 520], .fix true 177 [518, 519, 520], .fix true 178 [518,
     519, 520, 521], .fix true 179 [518, 519, 520, 521], .fix true 182 [537], .fix true 183
     [537], .fix true 184 [537, 538], .fix true 185 [537, 538], .fix true 186 [537, 538, 539],
     .fix true 187 [537, 538, 539], .fix true 188 [537, 538, 539, 540], .fix true 189 [537, 538,
     539, 540], .fix true 192 [556], .fix true 193 [556], .fix true 194 [556, 557], .fix true
     195 [556, 557], .fix true 196 [556, 557, 558], .fix true 197 [556, 557, 558], .fix true 198
     [556, 557, 558, 559], .fix true 199 [556, 557, 558, 559]],
   [.cx 60 172, .cx 177 49, .cx 178 50, .cx 67 182, .cx 187 52, .cx 188 53, .cx 74 192, .cx 197
     55, .cx 198 56],
   [.m1 false 172 522, .m1 true 170 523, .m1 true 171 524, .m1 true 173 525, .m1 true 174 526,
     .m1 true 175 527, .m1 true 176 528, .m1 true 177 529, .m1 true 178 530, .m1 true 179 531,
     .m1 false 182 541, .m1 true 180 542, .m1 true 181 543, .m1 true 183 544, .m1 true 184 545,
     .m1 true 185 546, .m1 true 186 547, .m1 true 187 548, .m1 true 188 549, .m1 true 189 550,
     .m1 false 192 560, .m1 true 190 561, .m1 true 191 562, .m1 true 193 563, .m1 true 194 564,
     .m1 true 195 565, .m1 true 196 566, .m1 true 197 567, .m1 true 198 568, .m1 true 199 569],
   [.fix false 60 [523, 524, 525, 526, 527, 528, 529, 530, 531], .fix true 49 [522], .fix true
     50 [522], .fix false 67 [542, 543, 544, 545, 546, 547, 548, 549, 550], .fix true 52 [541],
     .fix true 53 [541], .fix false 74 [561, 562, 563, 564, 565, 566, 567, 568, 569], .fix true
     55 [560], .fix true 56 [560]],
   [.prep true 170, .prep true 171, .prep true 172, .prep true 173, .prep true 174, .prep true
     175, .prep true 176, .prep true 177, .prep true 178, .prep true 179, .prep true 180, .prep
     true 181, .prep true 182, .prep true 183, .prep true 184, .prep true 185, .prep true 186,
     .prep true 187, .prep true 188, .prep true 189, .prep true 190, .prep true 191, .prep true
     192, .prep true 193, .prep true 194, .prep true 195, .prep true 196, .prep true 197, .prep
     true 198, .prep true 199],
   [.m2 false 170 171 570, .m2 false 172 173 571, .m2 false 174 175 572, .m2 false 176 177 573,
     .m2 false 178 179 574, .m2 false 180 181 589, .m2 false 182 183 590, .m2 false 184 185 591,
     .m2 false 186 187 592, .m2 false 188 189 593, .m2 false 190 191 608, .m2 false 192 193 609,
     .m2 false 194 195 610, .m2 false 196 197 611, .m2 false 198 199 612],
   [.fix true 171 [570], .fix true 173 [571], .fix true 175 [572], .fix true 177 [573], .fix
     true 179 [574], .fix true 181 [589], .fix true 183 [590], .fix true 185 [591], .fix true
     187 [592], .fix true 189 [593], .fix true 191 [608], .fix true 193 [609], .fix true 195
     [610], .fix true 197 [611], .fix true 199 [612]],
   [.m2 false 171 172 575, .m2 false 173 174 576, .m2 false 175 176 577, .m2 false 177 178 578,
     .m2 false 181 182 594, .m2 false 183 184 595, .m2 false 185 186 596, .m2 false 187 188 597,
     .m2 false 191 192 613, .m2 false 193 194 614, .m2 false 195 196 615, .m2 false 197 198 616],
   [.fix true 172 [575], .fix true 173 [575], .fix true 174 [575, 576], .fix true 175 [575,
     576], .fix true 176 [575, 576, 577], .fix true 177 [575, 576, 577], .fix true 178 [575,
     576, 577, 578], .fix true 179 [575, 576, 577, 578], .fix true 182 [594], .fix true 183
     [594], .fix true 184 [594, 595], .fix true 185 [594, 595], .fix true 186 [594, 595, 596],
     .fix true 187 [594, 595, 596], .fix true 188 [594, 595, 596, 597], .fix true 189 [594, 595,
     596, 597], .fix true 192 [613], .fix true 193 [613], .fix true 194 [613, 614], .fix true
     195 [613, 614], .fix true 196 [613, 614, 615], .fix true 197 [613, 614, 615], .fix true 198
     [613, 614, 615, 616], .fix true 199 [613, 614, 615, 616]],
   [.cx 61 173, .cx 179 51, .cx 68 183, .cx 189 54, .cx 75 193, .cx 199 57],
   [.m1 false 173 579, .m1 true 170 580, .m1 true 171 581, .m1 true 172 582, .m1 true 174 583,
     .m1 true 175 584, .m1 true 176 585, .m1 true 177 586, .m1 true 178 587, .m1 true 179 588,
     .m1 false 183 598, .m1 true 180 599, .m1 true 181 600, .m1 true 182 601, .m1 true 184 602,
     .m1 true 185 603, .m1 true 186 604, .m1 true 187 605, .m1 true 188 606, .m1 true 189 607,
     .m1 false 193 617, .m1 true 190 618, .m1 true 191 619, .m1 true 192 620, .m1 true 194 621,
     .m1 true 195 622, .m1 true 196 623, .m1 true 197 624, .m1 true 198 625, .m1 true 199 626],
   [.fix false 61 [580, 581, 582, 583, 584, 585, 586, 587, 588], .fix true 51 [579], .fix false
     68 [599, 600, 601, 602, 603, 604, 605, 606, 607], .fix true 54 [598], .fix false 75 [618,
     619, 620, 621, 622, 623, 624, 625, 626], .fix true 57 [617]],
   [.prep true 170, .prep true 171, .prep true 172, .prep true 173, .prep true 174, .prep true
     175, .prep true 176, .prep true 177, .prep true 178, .prep true 179, .prep true 180, .prep
     true 181, .prep true 182, .prep true 183, .prep true 184, .prep true 185, .prep true 186,
     .prep true 187, .prep true 188, .prep true 189, .prep true 190, .prep true 191, .prep true
     192, .prep true 193, .prep true 194, .prep true 195, .prep true 196, .prep true 197, .prep
     true 198, .prep true 199],
   [.m2 false 170 171 627, .m2 false 172 173 628, .m2 false 174 175 629, .m2 false 176 177 630,
     .m2 false 178 179 631, .m2 false 180 181 646, .m2 false 182 183 647, .m2 false 184 185 648,
     .m2 false 186 187 649, .m2 false 188 189 650, .m2 false 190 191 665, .m2 false 192 193 666,
     .m2 false 194 195 667, .m2 false 196 197 668, .m2 false 198 199 669],
   [.fix true 171 [627], .fix true 173 [628], .fix true 175 [629], .fix true 177 [630], .fix
     true 179 [631], .fix true 181 [646], .fix true 183 [647], .fix true 185 [648], .fix true
     187 [649], .fix true 189 [650], .fix true 191 [665], .fix true 193 [666], .fix true 195
     [667], .fix true 197 [668], .fix true 199 [669]]]

/-- Layers 60 to 79 of the circuit. -/
def prog3 : List (List Gate) :=
  [[.m2 false 171 172 632, .m2 false 173 174 633, .m2 false 175 176 634, .m2 false 177 178 635,
     .m2 false 181 182 651, .m2 false 183 184 652, .m2 false 185 186 653, .m2 false 187 188 654,
     .m2 false 191 192 670, .m2 false 193 194 671, .m2 false 195 196 672, .m2 false 197 198 673],
   [.fix true 172 [632], .fix true 173 [632], .fix true 174 [632, 633], .fix true 175 [632,
     633], .fix true 176 [632, 633, 634], .fix true 177 [632, 633, 634], .fix true 178 [632,
     633, 634, 635], .fix true 179 [632, 633, 634, 635], .fix true 182 [651], .fix true 183
     [651], .fix true 184 [651, 652], .fix true 185 [651, 652], .fix true 186 [651, 652, 653],
     .fix true 187 [651, 652, 653], .fix true 188 [651, 652, 653, 654], .fix true 189 [651, 652,
     653, 654], .fix true 192 [670], .fix true 193 [670], .fix true 194 [670, 671], .fix true
     195 [670, 671], .fix true 196 [670, 671, 672], .fix true 197 [670, 671, 672], .fix true 198
     [670, 671, 672, 673], .fix true 199 [670, 671, 672, 673]],
   [.cx 62 174, .cx 177 49, .cx 179 51, .cx 69 184, .cx 187 52, .cx 189 54, .cx 76 194, .cx 197
     55, .cx 199 57],
   [.m1 false 174 636, .m1 true 170 637, .m1 true 171 638, .m1 true 172 639, .m1 true 173 640,
     .m1 true 175 641, .m1 true 176 642, .m1 true 177 643, .m1 true 178 644, .m1 true 179 645,
     .m1 false 184 655, .m1 true 180 656, .m1 true 181 657, .m1 true 182 658, .m1 true 183 659,
     .m1 true 185 660, .m1 true 186 661, .m1 true 187 662, .m1 true 188 663, .m1 true 189 664,
     .m1 false 194 674, .m1 true 190 675, .m1 true 191 676, .m1 true 192 677, .m1 true 193 678,
     .m1 true 195 679, .m1 true 196 680, .m1 true 197 681, .m1 true 198 682, .m1 true 199 683],
   [.fix false 62 [637, 638, 639, 640, 641, 642, 643, 644, 645], .fix true 49 [636], .fix true
     51 [636], .fix false 69 [656, 657, 658, 659, 660, 661, 662, 663, 664], .fix true 52 [655],
     .fix true 54 [655], .fix false 76 [675, 676, 677, 678, 679, 680, 681, 682, 683], .fix true
     55 [674], .fix true 57 [674]],
   [.prep true 170, .prep true 171, .prep true 172, .prep true 173, .prep true 174, .prep true
     175, .prep true 176, .prep true 177, .prep true 178, .prep true 179, .prep true 180, .prep
     true 181, .prep true 182, .prep true 183, .prep true 184, .prep true 185, .prep true 186,
     .prep true 187, .prep true 188, .prep true 189, .prep true 190, .prep true 191, .prep true
     192, .prep true 193, .prep true 194, .prep true 195, .prep true 196, .prep true 197, .prep
     true 198, .prep true 199],
   [.m2 false 170 171 684, .m2 false 172 173 685, .m2 false 174 175 686, .m2 false 176 177 687,
     .m2 false 178 179 688, .m2 false 180 181 703, .m2 false 182 183 704, .m2 false 184 185 705,
     .m2 false 186 187 706, .m2 false 188 189 707, .m2 false 190 191 722, .m2 false 192 193 723,
     .m2 false 194 195 724, .m2 false 196 197 725, .m2 false 198 199 726],
   [.fix true 171 [684], .fix true 173 [685], .fix true 175 [686], .fix true 177 [687], .fix
     true 179 [688], .fix true 181 [703], .fix true 183 [704], .fix true 185 [705], .fix true
     187 [706], .fix true 189 [707], .fix true 191 [722], .fix true 193 [723], .fix true 195
     [724], .fix true 197 [725], .fix true 199 [726]],
   [.m2 false 171 172 689, .m2 false 173 174 690, .m2 false 175 176 691, .m2 false 177 178 692,
     .m2 false 181 182 708, .m2 false 183 184 709, .m2 false 185 186 710, .m2 false 187 188 711,
     .m2 false 191 192 727, .m2 false 193 194 728, .m2 false 195 196 729, .m2 false 197 198 730],
   [.fix true 172 [689], .fix true 173 [689], .fix true 174 [689, 690], .fix true 175 [689,
     690], .fix true 176 [689, 690, 691], .fix true 177 [689, 690, 691], .fix true 178 [689,
     690, 691, 692], .fix true 179 [689, 690, 691, 692], .fix true 182 [708], .fix true 183
     [708], .fix true 184 [708, 709], .fix true 185 [708, 709], .fix true 186 [708, 709, 710],
     .fix true 187 [708, 709, 710], .fix true 188 [708, 709, 710, 711], .fix true 189 [708, 709,
     710, 711], .fix true 192 [727], .fix true 193 [727], .fix true 194 [727, 728], .fix true
     195 [727, 728], .fix true 196 [727, 728, 729], .fix true 197 [727, 728, 729], .fix true 198
     [727, 728, 729, 730], .fix true 199 [727, 728, 729, 730]],
   [.cx 63 175, .cx 178 50, .cx 179 51, .cx 70 185, .cx 188 53, .cx 189 54, .cx 77 195, .cx 198
     56, .cx 199 57],
   [.m1 false 175 693, .m1 true 170 694, .m1 true 171 695, .m1 true 172 696, .m1 true 173 697,
     .m1 true 174 698, .m1 true 176 699, .m1 true 177 700, .m1 true 178 701, .m1 true 179 702,
     .m1 false 185 712, .m1 true 180 713, .m1 true 181 714, .m1 true 182 715, .m1 true 183 716,
     .m1 true 184 717, .m1 true 186 718, .m1 true 187 719, .m1 true 188 720, .m1 true 189 721,
     .m1 false 195 731, .m1 true 190 732, .m1 true 191 733, .m1 true 192 734, .m1 true 193 735,
     .m1 true 194 736, .m1 true 196 737, .m1 true 197 738, .m1 true 198 739, .m1 true 199 740],
   [.fix false 63 [694, 695, 696, 697, 698, 699, 700, 701, 702], .fix true 50 [693], .fix true
     51 [693], .fix false 70 [713, 714, 715, 716, 717, 718, 719, 720, 721], .fix true 53 [712],
     .fix true 54 [712], .fix false 77 [732, 733, 734, 735, 736, 737, 738, 739, 740], .fix true
     56 [731], .fix true 57 [731]],
   [.prep true 170, .prep true 171, .prep true 172, .prep true 173, .prep true 174, .prep true
     175, .prep true 176, .prep true 177, .prep true 178, .prep true 179, .prep true 180, .prep
     true 181, .prep true 182, .prep true 183, .prep true 184, .prep true 185, .prep true 186,
     .prep true 187, .prep true 188, .prep true 189, .prep true 190, .prep true 191, .prep true
     192, .prep true 193, .prep true 194, .prep true 195, .prep true 196, .prep true 197, .prep
     true 198, .prep true 199],
   [.m2 false 170 171 741, .m2 false 172 173 742, .m2 false 174 175 743, .m2 false 176 177 744,
     .m2 false 178 179 745, .m2 false 180 181 760, .m2 false 182 183 761, .m2 false 184 185 762,
     .m2 false 186 187 763, .m2 false 188 189 764, .m2 false 190 191 779, .m2 false 192 193 780,
     .m2 false 194 195 781, .m2 false 196 197 782, .m2 false 198 199 783],
   [.fix true 171 [741], .fix true 173 [742], .fix true 175 [743], .fix true 177 [744], .fix
     true 179 [745], .fix true 181 [760], .fix true 183 [761], .fix true 185 [762], .fix true
     187 [763], .fix true 189 [764], .fix true 191 [779], .fix true 193 [780], .fix true 195
     [781], .fix true 197 [782], .fix true 199 [783]],
   [.m2 false 171 172 746, .m2 false 173 174 747, .m2 false 175 176 748, .m2 false 177 178 749,
     .m2 false 181 182 765, .m2 false 183 184 766, .m2 false 185 186 767, .m2 false 187 188 768,
     .m2 false 191 192 784, .m2 false 193 194 785, .m2 false 195 196 786, .m2 false 197 198 787],
   [.fix true 172 [746], .fix true 173 [746], .fix true 174 [746, 747], .fix true 175 [746,
     747], .fix true 176 [746, 747, 748], .fix true 177 [746, 747, 748], .fix true 178 [746,
     747, 748, 749], .fix true 179 [746, 747, 748, 749], .fix true 182 [765], .fix true 183
     [765], .fix true 184 [765, 766], .fix true 185 [765, 766], .fix true 186 [765, 766, 767],
     .fix true 187 [765, 766, 767], .fix true 188 [765, 766, 767, 768], .fix true 189 [765, 766,
     767, 768], .fix true 192 [784], .fix true 193 [784], .fix true 194 [784, 785], .fix true
     195 [784, 785], .fix true 196 [784, 785, 786], .fix true 197 [784, 785, 786], .fix true 198
     [784, 785, 786, 787], .fix true 199 [784, 785, 786, 787]],
   [.cx 64 176, .cx 177 49, .cx 178 50, .cx 179 51, .cx 71 186, .cx 187 52, .cx 188 53, .cx 189
     54, .cx 78 196, .cx 197 55, .cx 198 56, .cx 199 57],
   [.m1 false 176 750, .m1 true 170 751, .m1 true 171 752, .m1 true 172 753, .m1 true 173 754,
     .m1 true 174 755, .m1 true 175 756, .m1 true 177 757, .m1 true 178 758, .m1 true 179 759,
     .m1 false 186 769, .m1 true 180 770, .m1 true 181 771, .m1 true 182 772, .m1 true 183 773,
     .m1 true 184 774, .m1 true 185 775, .m1 true 187 776, .m1 true 188 777, .m1 true 189 778,
     .m1 false 196 788, .m1 true 190 789, .m1 true 191 790, .m1 true 192 791, .m1 true 193 792,
     .m1 true 194 793, .m1 true 195 794, .m1 true 197 795, .m1 true 198 796, .m1 true 199 797]]

/-- Layers 80 to 99 of the circuit. -/
def prog4 : List (List Gate) :=
  [[.fix false 64 [751, 752, 753, 754, 755, 756, 757, 758, 759], .fix true 49 [750], .fix true
     50 [750], .fix true 51 [750], .fix false 71 [770, 771, 772, 773, 774, 775, 776, 777, 778],
     .fix true 52 [769], .fix true 53 [769], .fix true 54 [769], .fix false 78 [789, 790, 791,
     792, 793, 794, 795, 796, 797], .fix true 55 [788], .fix true 56 [788], .fix true 57 [788]],
   [.m1 true 58 798, .m1 true 59 799, .m1 true 60 800, .m1 true 61 801, .m1 true 62 802, .m1
     true 63 803, .m1 true 64 804, .m1 true 65 805, .m1 true 66 806, .m1 true 67 807, .m1 true
     68 808, .m1 true 69 809, .m1 true 70 810, .m1 true 71 811, .m1 true 72 812, .m1 true 73
     813, .m1 true 74 814, .m1 true 75 815, .m1 true 76 816, .m1 true 77 817, .m1 true 78 818],
   [.prep false 79, .prep false 80, .prep false 81, .prep false 82, .prep false 83, .prep false
     84, .prep false 85, .prep false 86, .prep false 87, .prep false 88, .prep false 89, .prep
     false 90, .prep false 91, .prep false 92, .prep false 93, .prep false 94, .prep false 95,
     .prep false 96, .prep false 97, .prep false 98, .prep false 99],
   [.prep false 107, .prep false 117, .prep false 127, .prep false 137, .prep false 147, .prep
     false 157, .prep false 167, .prep false 177, .prep false 187, .prep false 197, .prep false
     108, .prep false 118, .prep false 128, .prep false 138, .prep false 148, .prep false 158,
     .prep false 168, .prep false 178, .prep false 188, .prep false 198, .prep false 109, .prep
     false 119, .prep false 129, .prep false 139, .prep false 149, .prep false 159, .prep false
     169, .prep false 179, .prep false 189, .prep false 199],
   [.m2 true 107 117 819, .m2 true 127 137 820, .m2 true 147 157 821, .m2 true 167 177 822, .m2
     true 187 197 823, .m2 true 108 118 838, .m2 true 128 138 839, .m2 true 148 158 840, .m2
     true 168 178 841, .m2 true 188 198 842, .m2 true 109 119 857, .m2 true 129 139 858, .m2
     true 149 159 859, .m2 true 169 179 860, .m2 true 189 199 861],
   [.fix false 117 [819], .fix false 137 [820], .fix false 157 [821], .fix false 177 [822], .fix
     false 197 [823], .fix false 118 [838], .fix false 138 [839], .fix false 158 [840], .fix
     false 178 [841], .fix false 198 [842], .fix false 119 [857], .fix false 139 [858], .fix
     false 159 [859], .fix false 179 [860], .fix false 199 [861]],
   [.m2 true 117 127 824, .m2 true 137 147 825, .m2 true 157 167 826, .m2 true 177 187 827, .m2
     true 118 128 843, .m2 true 138 148 844, .m2 true 158 168 845, .m2 true 178 188 846, .m2
     true 119 129 862, .m2 true 139 149 863, .m2 true 159 169 864, .m2 true 179 189 865],
   [.fix false 127 [824], .fix false 137 [824], .fix false 147 [824, 825], .fix false 157 [824,
     825], .fix false 167 [824, 825, 826], .fix false 177 [824, 825, 826], .fix false 187 [824,
     825, 826, 827], .fix false 197 [824, 825, 826, 827], .fix false 128 [843], .fix false 138
     [843], .fix false 148 [843, 844], .fix false 158 [843, 844], .fix false 168 [843, 844,
     845], .fix false 178 [843, 844, 845], .fix false 188 [843, 844, 845, 846], .fix false 198
     [843, 844, 845, 846], .fix false 129 [862], .fix false 139 [862], .fix false 149 [862,
     863], .fix false 159 [862, 863], .fix false 169 [862, 863, 864], .fix false 179 [862, 863,
     864], .fix false 189 [862, 863, 864, 865], .fix false 199 [862, 863, 864, 865]],
   [.cx 107 79, .cx 49 177, .cx 108 80, .cx 50 178, .cx 109 81, .cx 51 179],
   [.m1 true 107 828, .m1 false 117 829, .m1 false 127 830, .m1 false 137 831, .m1 false 147
     832, .m1 false 157 833, .m1 false 167 834, .m1 false 177 835, .m1 false 187 836, .m1 false
     197 837, .m1 true 108 847, .m1 false 118 848, .m1 false 128 849, .m1 false 138 850, .m1
     false 148 851, .m1 false 158 852, .m1 false 168 853, .m1 false 178 854, .m1 false 188 855,
     .m1 false 198 856, .m1 true 109 866, .m1 false 119 867, .m1 false 129 868, .m1 false 139
     869, .m1 false 149 870, .m1 false 159 871, .m1 false 169 872, .m1 false 179 873, .m1 false
     189 874, .m1 false 199 875],
   [.fix true 79 [829, 830, 831, 832, 833, 834, 835, 836, 837], .fix false 49 [828], .fix true
     80 [848, 849, 850, 851, 852, 853, 854, 855, 856], .fix false 50 [847], .fix true 81 [867,
     868, 869, 870, 871, 872, 873, 874, 875], .fix false 51 [866]],
   [.prep false 107, .prep false 117, .prep false 127, .prep false 137, .prep false 147, .prep
     false 157, .prep false 167, .prep false 177, .prep false 187, .prep false 197, .prep false
     108, .prep false 118, .prep false 128, .prep false 138, .prep false 148, .prep false 158,
     .prep false 168, .prep false 178, .prep false 188, .prep false 198, .prep false 109, .prep
     false 119, .prep false 129, .prep false 139, .prep false 149, .prep false 159, .prep false
     169, .prep false 179, .prep false 189, .prep false 199],
   [.m2 true 107 117 876, .m2 true 127 137 877, .m2 true 147 157 878, .m2 true 167 177 879, .m2
     true 187 197 880, .m2 true 108 118 895, .m2 true 128 138 896, .m2 true 148 158 897, .m2
     true 168 178 898, .m2 true 188 198 899, .m2 true 109 119 914, .m2 true 129 139 915, .m2
     true 149 159 916, .m2 true 169 179 917, .m2 true 189 199 918],
   [.fix false 117 [876], .fix false 137 [877], .fix false 157 [878], .fix false 177 [879], .fix
     false 197 [880], .fix false 118 [895], .fix false 138 [896], .fix false 158 [897], .fix
     false 178 [898], .fix false 198 [899], .fix false 119 [914], .fix false 139 [915], .fix
     false 159 [916], .fix false 179 [917], .fix false 199 [918]],
   [.m2 true 117 127 881, .m2 true 137 147 882, .m2 true 157 167 883, .m2 true 177 187 884, .m2
     true 118 128 900, .m2 true 138 148 901, .m2 true 158 168 902, .m2 true 178 188 903, .m2
     true 119 129 919, .m2 true 139 149 920, .m2 true 159 169 921, .m2 true 179 189 922],
   [.fix false 127 [881], .fix false 137 [881], .fix false 147 [881, 882], .fix false 157 [881,
     882], .fix false 167 [881, 882, 883], .fix false 177 [881, 882, 883], .fix false 187 [881,
     882, 883, 884], .fix false 197 [881, 882, 883, 884], .fix false 128 [900], .fix false 138
     [900], .fix false 148 [900, 901], .fix false 158 [900, 901], .fix false 168 [900, 901,
     902], .fix false 178 [900, 901, 902], .fix false 188 [900, 901, 902, 903], .fix false 198
     [900, 901, 902, 903], .fix false 129 [919], .fix false 139 [919], .fix false 149 [919,
     920], .fix false 159 [919, 920], .fix false 169 [919, 920, 921], .fix false 179 [919, 920,
     921], .fix false 189 [919, 920, 921, 922], .fix false 199 [919, 920, 921, 922]],
   [.cx 117 82, .cx 52 187, .cx 118 83, .cx 53 188, .cx 119 84, .cx 54 189],
   [.m1 true 117 885, .m1 false 107 886, .m1 false 127 887, .m1 false 137 888, .m1 false 147
     889, .m1 false 157 890, .m1 false 167 891, .m1 false 177 892, .m1 false 187 893, .m1 false
     197 894, .m1 true 118 904, .m1 false 108 905, .m1 false 128 906, .m1 false 138 907, .m1
     false 148 908, .m1 false 158 909, .m1 false 168 910, .m1 false 178 911, .m1 false 188 912,
     .m1 false 198 913, .m1 true 119 923, .m1 false 109 924, .m1 false 129 925, .m1 false 139
     926, .m1 false 149 927, .m1 false 159 928, .m1 false 169 929, .m1 false 179 930, .m1 false
     189 931, .m1 false 199 932],
   [.fix true 82 [886, 887, 888, 889, 890, 891, 892, 893, 894], .fix false 52 [885], .fix true
     83 [905, 906, 907, 908, 909, 910, 911, 912, 913], .fix false 53 [904], .fix true 84 [924,
     925, 926, 927, 928, 929, 930, 931, 932], .fix false 54 [923]],
   [.prep false 107, .prep false 117, .prep false 127, .prep false 137, .prep false 147, .prep
     false 157, .prep false 167, .prep false 177, .prep false 187, .prep false 197, .prep false
     108, .prep false 118, .prep false 128, .prep false 138, .prep false 148, .prep false 158,
     .prep false 168, .prep false 178, .prep false 188, .prep false 198, .prep false 109, .prep
     false 119, .prep false 129, .prep false 139, .prep false 149, .prep false 159, .prep false
     169, .prep false 179, .prep false 189, .prep false 199]]

/-- Layers 100 to 119 of the circuit. -/
def prog5 : List (List Gate) :=
  [[.m2 true 107 117 933, .m2 true 127 137 934, .m2 true 147 157 935, .m2 true 167 177 936, .m2
     true 187 197 937, .m2 true 108 118 952, .m2 true 128 138 953, .m2 true 148 158 954, .m2
     true 168 178 955, .m2 true 188 198 956, .m2 true 109 119 971, .m2 true 129 139 972, .m2
     true 149 159 973, .m2 true 169 179 974, .m2 true 189 199 975],
   [.fix false 117 [933], .fix false 137 [934], .fix false 157 [935], .fix false 177 [936], .fix
     false 197 [937], .fix false 118 [952], .fix false 138 [953], .fix false 158 [954], .fix
     false 178 [955], .fix false 198 [956], .fix false 119 [971], .fix false 139 [972], .fix
     false 159 [973], .fix false 179 [974], .fix false 199 [975]],
   [.m2 true 117 127 938, .m2 true 137 147 939, .m2 true 157 167 940, .m2 true 177 187 941, .m2
     true 118 128 957, .m2 true 138 148 958, .m2 true 158 168 959, .m2 true 178 188 960, .m2
     true 119 129 976, .m2 true 139 149 977, .m2 true 159 169 978, .m2 true 179 189 979],
   [.fix false 127 [938], .fix false 137 [938], .fix false 147 [938, 939], .fix false 157 [938,
     939], .fix false 167 [938, 939, 940], .fix false 177 [938, 939, 940], .fix false 187 [938,
     939, 940, 941], .fix false 197 [938, 939, 940, 941], .fix false 128 [957], .fix false 138
     [957], .fix false 148 [957, 958], .fix false 158 [957, 958], .fix false 168 [957, 958,
     959], .fix false 178 [957, 958, 959], .fix false 188 [957, 958, 959, 960], .fix false 198
     [957, 958, 959, 960], .fix false 129 [976], .fix false 139 [976], .fix false 149 [976,
     977], .fix false 159 [976, 977], .fix false 169 [976, 977, 978], .fix false 179 [976, 977,
     978], .fix false 189 [976, 977, 978, 979], .fix false 199 [976, 977, 978, 979]],
   [.cx 127 85, .cx 49 177, .cx 52 187, .cx 128 86, .cx 50 178, .cx 53 188, .cx 129 87, .cx 51
     179, .cx 54 189],
   [.m1 true 127 942, .m1 false 107 943, .m1 false 117 944, .m1 false 137 945, .m1 false 147
     946, .m1 false 157 947, .m1 false 167 948, .m1 false 177 949, .m1 false 187 950, .m1 false
     197 951, .m1 true 128 961, .m1 false 108 962, .m1 false 118 963, .m1 false 138 964, .m1
     false 148 965, .m1 false 158 966, .m1 false 168 967, .m1 false 178 968, .m1 false 188 969,
     .m1 false 198 970, .m1 true 129 980, .m1 false 109 981, .m1 false 119 982, .m1 false 139
     983, .m1 false 149 984, .m1 false 159 985, .m1 false 169 986, .m1 false 179 987, .m1 false
     189 988, .m1 false 199 989],
   [.fix true 85 [943, 944, 945, 946, 947, 948, 949, 950, 951], .fix false 49 [942], .fix false
     52 [942], .fix true 86 [962, 963, 964, 965, 966, 967, 968, 969, 970], .fix false 50 [961],
     .fix false 53 [961], .fix true 87 [981, 982, 983, 984, 985, 986, 987, 988, 989], .fix false
     51 [980], .fix false 54 [980]],
   [.prep false 107, .prep false 117, .prep false 127, .prep false 137, .prep false 147, .prep
     false 157, .prep false 167, .prep false 177, .prep false 187, .prep false 197, .prep false
     108, .prep false 118, .prep false 128, .prep false 138, .prep false 148, .prep false 158,
     .prep false 168, .prep false 178, .prep false 188, .prep false 198, .prep false 109, .prep
     false 119, .prep false 129, .prep false 139, .prep false 149, .prep false 159, .prep false
     169, .prep false 179, .prep false 189, .prep false 199],
   [.m2 true 107 117 990, .m2 true 127 137 991, .m2 true 147 157 992, .m2 true 167 177 993, .m2
     true 187 197 994, .m2 true 108 118 1009, .m2 true 128 138 1010, .m2 true 148 158 1011, .m2
     true 168 178 1012, .m2 true 188 198 1013, .m2 true 109 119 1028, .m2 true 129 139 1029, .m2
     true 149 159 1030, .m2 true 169 179 1031, .m2 true 189 199 1032],
   [.fix false 117 [990], .fix false 137 [991], .fix false 157 [992], .fix false 177 [993], .fix
     false 197 [994], .fix false 118 [1009], .fix false 138 [1010], .fix false 158 [1011], .fix
     false 178 [1012], .fix false 198 [1013], .fix false 119 [1028], .fix false 139 [1029], .fix
     false 159 [1030], .fix false 179 [1031], .fix false 199 [1032]],
   [.m2 true 117 127 995, .m2 true 137 147 996, .m2 true 157 167 997, .m2 true 177 187 998, .m2
     true 118 128 1014, .m2 true 138 148 1015, .m2 true 158 168 1016, .m2 true 178 188 1017, .m2
     true 119 129 1033, .m2 true 139 149 1034, .m2 true 159 169 1035, .m2 true 179 189 1036],
   [.fix false 127 [995], .fix false 137 [995], .fix false 147 [995, 996], .fix false 157 [995,
     996], .fix false 167 [995, 996, 997], .fix false 177 [995, 996, 997], .fix false 187 [995,
     996, 997, 998], .fix false 197 [995, 996, 997, 998], .fix false 128 [1014], .fix false 138
     [1014], .fix false 148 [1014, 1015], .fix false 158 [1014, 1015], .fix false 168 [1014,
     1015, 1016], .fix false 178 [1014, 1015, 1016], .fix false 188 [1014, 1015, 1016, 1017],
     .fix false 198 [1014, 1015, 1016, 1017], .fix false 129 [1033], .fix false 139 [1033], .fix
     false 149 [1033, 1034], .fix false 159 [1033, 1034], .fix false 169 [1033, 1034, 1035],
     .fix false 179 [1033, 1034, 1035], .fix false 189 [1033, 1034, 1035, 1036], .fix false 199
     [1033, 1034, 1035, 1036]],
   [.cx 137 88, .cx 55 197, .cx 138 89, .cx 56 198, .cx 139 90, .cx 57 199],
   [.m1 true 137 999, .m1 false 107 1000, .m1 false 117 1001, .m1 false 127 1002, .m1 false 147
     1003, .m1 false 157 1004, .m1 false 167 1005, .m1 false 177 1006, .m1 false 187 1007, .m1
     false 197 1008, .m1 true 138 1018, .m1 false 108 1019, .m1 false 118 1020, .m1 false 128
     1021, .m1 false 148 1022, .m1 false 158 1023, .m1 false 168 1024, .m1 false 178 1025, .m1
     false 188 1026, .m1 false 198 1027, .m1 true 139 1037, .m1 false 109 1038, .m1 false 119
     1039, .m1 false 129 1040, .m1 false 149 1041, .m1 false 159 1042, .m1 false 169 1043, .m1
     false 179 1044, .m1 false 189 1045, .m1 false 199 1046],
   [.fix true 88 [1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008], .fix false 55 [999],
     .fix true 89 [1019, 1020, 1021, 1022, 1023, 1024, 1025, 1026, 1027], .fix false 56 [1018],
     .fix true 90 [1038, 1039, 1040, 1041, 1042, 1043, 1044, 1045, 1046], .fix false 57 [1037]],
   [.prep false 107, .prep false 117, .prep false 127, .prep false 137, .prep false 147, .prep
     false 157, .prep false 167, .prep false 177, .prep false 187, .prep false 197, .prep false
     108, .prep false 118, .prep false 128, .prep false 138, .prep false 148, .prep false 158,
     .prep false 168, .prep false 178, .prep false 188, .prep false 198, .prep false 109, .prep
     false 119, .prep false 129, .prep false 139, .prep false 149, .prep false 159, .prep false
     169, .prep false 179, .prep false 189, .prep false 199],
   [.m2 true 107 117 1047, .m2 true 127 137 1048, .m2 true 147 157 1049, .m2 true 167 177 1050,
     .m2 true 187 197 1051, .m2 true 108 118 1066, .m2 true 128 138 1067, .m2 true 148 158 1068,
     .m2 true 168 178 1069, .m2 true 188 198 1070, .m2 true 109 119 1085, .m2 true 129 139 1086,
     .m2 true 149 159 1087, .m2 true 169 179 1088, .m2 true 189 199 1089],
   [.fix false 117 [1047], .fix false 137 [1048], .fix false 157 [1049], .fix false 177 [1050],
     .fix false 197 [1051], .fix false 118 [1066], .fix false 138 [1067], .fix false 158 [1068],
     .fix false 178 [1069], .fix false 198 [1070], .fix false 119 [1085], .fix false 139 [1086],
     .fix false 159 [1087], .fix false 179 [1088], .fix false 199 [1089]],
   [.m2 true 117 127 1052, .m2 true 137 147 1053, .m2 true 157 167 1054, .m2 true 177 187 1055,
     .m2 true 118 128 1071, .m2 true 138 148 1072, .m2 true 158 168 1073, .m2 true 178 188 1074,
     .m2 true 119 129 1090, .m2 true 139 149 1091, .m2 true 159 169 1092, .m2 true 179 189 1093],
   [.fix false 127 [1052], .fix false 137 [1052], .fix false 147 [1052, 1053], .fix false 157
     [1052, 1053], .fix false 167 [1052, 1053, 1054], .fix false 177 [1052, 1053, 1054], .fix
     false 187 [1052, 1053, 1054, 1055], .fix false 197 [1052, 1053, 1054, 1055], .fix false 128
     [1071], .fix false 138 [1071], .fix false 148 [1071, 1072], .fix false 158 [1071, 1072],
     .fix false 168 [1071, 1072, 1073], .fix false 178 [1071, 1072, 1073], .fix false 188 [1071,
     1072, 1073, 1074], .fix false 198 [1071, 1072, 1073, 1074], .fix false 129 [1090], .fix
     false 139 [1090], .fix false 149 [1090, 1091], .fix false 159 [1090, 1091], .fix false 169
     [1090, 1091, 1092], .fix false 179 [1090, 1091, 1092], .fix false 189 [1090, 1091, 1092,
     1093], .fix false 199 [1090, 1091, 1092, 1093]]]

/-- Layers 120 to 139 of the circuit. -/
def prog6 : List (List Gate) :=
  [[.cx 147 91, .cx 49 177, .cx 55 197, .cx 148 92, .cx 50 178, .cx 56 198, .cx 149 93, .cx 51
     179, .cx 57 199],
   [.m1 true 147 1056, .m1 false 107 1057, .m1 false 117 1058, .m1 false 127 1059, .m1 false 137
     1060, .m1 false 157 1061, .m1 false 167 1062, .m1 false 177 1063, .m1 false 187 1064, .m1
     false 197 1065, .m1 true 148 1075, .m1 false 108 1076, .m1 false 118 1077, .m1 false 128
     1078, .m1 false 138 1079, .m1 false 158 1080, .m1 false 168 1081, .m1 false 178 1082, .m1
     false 188 1083, .m1 false 198 1084, .m1 true 149 1094, .m1 false 109 1095, .m1 false 119
     1096, .m1 false 129 1097, .m1 false 139 1098, .m1 false 159 1099, .m1 false 169 1100, .m1
     false 179 1101, .m1 false 189 1102, .m1 false 199 1103],
   [.fix true 91 [1057, 1058, 1059, 1060, 1061, 1062, 1063, 1064, 1065], .fix false 49 [1056],
     .fix false 55 [1056], .fix true 92 [1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084],
     .fix false 50 [1075], .fix false 56 [1075], .fix true 93 [1095, 1096, 1097, 1098, 1099,
     1100, 1101, 1102, 1103], .fix false 51 [1094], .fix false 57 [1094]],
   [.prep false 107, .prep false 117, .prep false 127, .prep false 137, .prep false 147, .prep
     false 157, .prep false 167, .prep false 177, .prep false 187, .prep false 197, .prep false
     108, .prep false 118, .prep false 128, .prep false 138, .prep false 148, .prep false 158,
     .prep false 168, .prep false 178, .prep false 188, .prep false 198, .prep false 109, .prep
     false 119, .prep false 129, .prep false 139, .prep false 149, .prep false 159, .prep false
     169, .prep false 179, .prep false 189, .prep false 199],
   [.m2 true 107 117 1104, .m2 true 127 137 1105, .m2 true 147 157 1106, .m2 true 167 177 1107,
     .m2 true 187 197 1108, .m2 true 108 118 1123, .m2 true 128 138 1124, .m2 true 148 158 1125,
     .m2 true 168 178 1126, .m2 true 188 198 1127, .m2 true 109 119 1142, .m2 true 129 139 1143,
     .m2 true 149 159 1144, .m2 true 169 179 1145, .m2 true 189 199 1146],
   [.fix false 117 [1104], .fix false 137 [1105], .fix false 157 [1106], .fix false 177 [1107],
     .fix false 197 [1108], .fix false 118 [1123], .fix false 138 [1124], .fix false 158 [1125],
     .fix false 178 [1126], .fix false 198 [1127], .fix false 119 [1142], .fix false 139 [1143],
     .fix false 159 [1144], .fix false 179 [1145], .fix false 199 [1146]],
   [.m2 true 117 127 1109, .m2 true 137 147 1110, .m2 true 157 167 1111, .m2 true 177 187 1112,
     .m2 true 118 128 1128, .m2 true 138 148 1129, .m2 true 158 168 1130, .m2 true 178 188 1131,
     .m2 true 119 129 1147, .m2 true 139 149 1148, .m2 true 159 169 1149, .m2 true 179 189 1150],
   [.fix false 127 [1109], .fix false 137 [1109], .fix false 147 [1109, 1110], .fix false 157
     [1109, 1110], .fix false 167 [1109, 1110, 1111], .fix false 177 [1109, 1110, 1111], .fix
     false 187 [1109, 1110, 1111, 1112], .fix false 197 [1109, 1110, 1111, 1112], .fix false 128
     [1128], .fix false 138 [1128], .fix false 148 [1128, 1129], .fix false 158 [1128, 1129],
     .fix false 168 [1128, 1129, 1130], .fix false 178 [1128, 1129, 1130], .fix false 188 [1128,
     1129, 1130, 1131], .fix false 198 [1128, 1129, 1130, 1131], .fix false 129 [1147], .fix
     false 139 [1147], .fix false 149 [1147, 1148], .fix false 159 [1147, 1148], .fix false 169
     [1147, 1148, 1149], .fix false 179 [1147, 1148, 1149], .fix false 189 [1147, 1148, 1149,
     1150], .fix false 199 [1147, 1148, 1149, 1150]],
   [.cx 157 94, .cx 52 187, .cx 55 197, .cx 158 95, .cx 53 188, .cx 56 198, .cx 159 96, .cx 54
     189, .cx 57 199],
   [.m1 true 157 1113, .m1 false 107 1114, .m1 false 117 1115, .m1 false 127 1116, .m1 false 137
     1117, .m1 false 147 1118, .m1 false 167 1119, .m1 false 177 1120, .m1 false 187 1121, .m1
     false 197 1122, .m1 true 158 1132, .m1 false 108 1133, .m1 false 118 1134, .m1 false 128
     1135, .m1 false 138 1136, .m1 false 148 1137, .m1 false 168 1138, .m1 false 178 1139, .m1
     false 188 1140, .m1 false 198 1141, .m1 true 159 1151, .m1 false 109 1152, .m1 false 119
     1153, .m1 false 129 1154, .m1 false 139 1155, .m1 false 149 1156, .m1 false 169 1157, .m1
     false 179 1158, .m1 false 189 1159, .m1 false 199 1160],
   [.fix true 94 [1114, 1115, 1116, 1117, 1118, 1119, 1120, 1121, 1122], .fix false 52 [1113],
     .fix false 55 [1113], .fix true 95 [1133, 1134, 1135, 1136, 1137, 1138, 1139, 1140, 1141],
     .fix false 53 [1132], .fix false 56 [1132], .fix true 96 [1152, 1153, 1154, 1155, 1156,
     1157, 1158, 1159, 1160], .fix false 54 [1151], .fix false 57 [1151]],
   [.prep false 107, .prep false 117, .prep false 127, .prep false 137, .prep false 147, .prep
     false 157, .prep false 167, .prep false 177, .prep false 187, .prep false 197, .prep false
     108, .prep false 118, .prep false 128, .prep false 138, .prep false 148, .prep false 158,
     .prep false 168, .prep false 178, .prep false 188, .prep false 198, .prep false 109, .prep
     false 119, .prep false 129, .prep false 139, .prep false 149, .prep false 159, .prep false
     169, .prep false 179, .prep false 189, .prep false 199],
   [.m2 true 107 117 1161, .m2 true 127 137 1162, .m2 true 147 157 1163, .m2 true 167 177 1164,
     .m2 true 187 197 1165, .m2 true 108 118 1180, .m2 true 128 138 1181, .m2 true 148 158 1182,
     .m2 true 168 178 1183, .m2 true 188 198 1184, .m2 true 109 119 1199, .m2 true 129 139 1200,
     .m2 true 149 159 1201, .m2 true 169 179 1202, .m2 true 189 199 1203],
   [.fix false 117 [1161], .fix false 137 [1162], .fix false 157 [1163], .fix false 177 [1164],
     .fix false 197 [1165], .fix false 118 [1180], .fix false 138 [1181], .fix false 158 [1182],
     .fix false 178 [1183], .fix false 198 [1184], .fix false 119 [1199], .fix false 139 [1200],
     .fix false 159 [1201], .fix false 179 [1202], .fix false 199 [1203]],
   [.m2 true 117 127 1166, .m2 true 137 147 1167, .m2 true 157 167 1168, .m2 true 177 187 1169,
     .m2 true 118 128 1185, .m2 true 138 148 1186, .m2 true 158 168 1187, .m2 true 178 188 1188,
     .m2 true 119 129 1204, .m2 true 139 149 1205, .m2 true 159 169 1206, .m2 true 179 189 1207],
   [.fix false 127 [1166], .fix false 137 [1166], .fix false 147 [1166, 1167], .fix false 157
     [1166, 1167], .fix false 167 [1166, 1167, 1168], .fix false 177 [1166, 1167, 1168], .fix
     false 187 [1166, 1167, 1168, 1169], .fix false 197 [1166, 1167, 1168, 1169], .fix false 128
     [1185], .fix false 138 [1185], .fix false 148 [1185, 1186], .fix false 158 [1185, 1186],
     .fix false 168 [1185, 1186, 1187], .fix false 178 [1185, 1186, 1187], .fix false 188 [1185,
     1186, 1187, 1188], .fix false 198 [1185, 1186, 1187, 1188], .fix false 129 [1204], .fix
     false 139 [1204], .fix false 149 [1204, 1205], .fix false 159 [1204, 1205], .fix false 169
     [1204, 1205, 1206], .fix false 179 [1204, 1205, 1206], .fix false 189 [1204, 1205, 1206,
     1207], .fix false 199 [1204, 1205, 1206, 1207]],
   [.cx 167 97, .cx 49 177, .cx 52 187, .cx 55 197, .cx 168 98, .cx 50 178, .cx 53 188, .cx 56
     198, .cx 169 99, .cx 51 179, .cx 54 189, .cx 57 199],
   [.m1 true 167 1170, .m1 false 107 1171, .m1 false 117 1172, .m1 false 127 1173, .m1 false 137
     1174, .m1 false 147 1175, .m1 false 157 1176, .m1 false 177 1177, .m1 false 187 1178, .m1
     false 197 1179, .m1 true 168 1189, .m1 false 108 1190, .m1 false 118 1191, .m1 false 128
     1192, .m1 false 138 1193, .m1 false 148 1194, .m1 false 158 1195, .m1 false 178 1196, .m1
     false 188 1197, .m1 false 198 1198, .m1 true 169 1208, .m1 false 109 1209, .m1 false 119
     1210, .m1 false 129 1211, .m1 false 139 1212, .m1 false 149 1213, .m1 false 159 1214, .m1
     false 179 1215, .m1 false 189 1216, .m1 false 199 1217],
   [.fix true 97 [1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179], .fix false 49 [1170],
     .fix false 52 [1170], .fix false 55 [1170], .fix true 98 [1190, 1191, 1192, 1193, 1194,
     1195, 1196, 1197, 1198], .fix false 50 [1189], .fix false 53 [1189], .fix false 56 [1189],
     .fix true 99 [1209, 1210, 1211, 1212, 1213, 1214, 1215, 1216, 1217], .fix false 51 [1208],
     .fix false 54 [1208], .fix false 57 [1208]],
   [.prep false 100, .prep false 101, .prep false 102, .prep false 103, .prep false 104, .prep
     false 105, .prep false 106, .prep false 107, .prep false 108, .prep false 109, .prep false
     110, .prep false 111, .prep false 112, .prep false 113, .prep false 114, .prep false 115,
     .prep false 116, .prep false 117, .prep false 118, .prep false 119, .prep false 120, .prep
     false 121, .prep false 122, .prep false 123, .prep false 124, .prep false 125, .prep false
     126, .prep false 127, .prep false 128, .prep false 129, .prep false 130, .prep false 131,
     .prep false 132, .prep false 133, .prep false 134, .prep false 135, .prep false 136, .prep
     false 137, .prep false 138, .prep false 139, .prep false 140, .prep false 141, .prep false
     142, .prep false 143, .prep false 144, .prep false 145, .prep false 146, .prep false 147,
     .prep false 148, .prep false 149, .prep false 150, .prep false 151, .prep false 152, .prep
     false 153, .prep false 154, .prep false 155, .prep false 156, .prep false 157, .prep false
     158, .prep false 159, .prep false 160, .prep false 161, .prep false 162, .prep false 163,
     .prep false 164, .prep false 165, .prep false 166, .prep false 167, .prep false 168, .prep
     false 169]]

/-- Layers 140 to 159 of the circuit. -/
def prog7 : List (List Gate) :=
  [[.m2 true 100 101 1218, .m2 true 102 103 1219, .m2 true 104 105 1220, .m2 true 106 107 1221,
     .m2 true 108 109 1222, .m2 true 110 111 1237, .m2 true 112 113 1238, .m2 true 114 115 1239,
     .m2 true 116 117 1240, .m2 true 118 119 1241, .m2 true 120 121 1256, .m2 true 122 123 1257,
     .m2 true 124 125 1258, .m2 true 126 127 1259, .m2 true 128 129 1260, .m2 true 130 131 1275,
     .m2 true 132 133 1276, .m2 true 134 135 1277, .m2 true 136 137 1278, .m2 true 138 139 1279,
     .m2 true 140 141 1294, .m2 true 142 143 1295, .m2 true 144 145 1296, .m2 true 146 147 1297,
     .m2 true 148 149 1298, .m2 true 150 151 1313, .m2 true 152 153 1314, .m2 true 154 155 1315,
     .m2 true 156 157 1316, .m2 true 158 159 1317, .m2 true 160 161 1332, .m2 true 162 163 1333,
     .m2 true 164 165 1334, .m2 true 166 167 1335, .m2 true 168 169 1336],
   [.fix false 101 [1218], .fix false 103 [1219], .fix false 105 [1220], .fix false 107 [1221],
     .fix false 109 [1222], .fix false 111 [1237], .fix false 113 [1238], .fix false 115 [1239],
     .fix false 117 [1240], .fix false 119 [1241], .fix false 121 [1256], .fix false 123 [1257],
     .fix false 125 [1258], .fix false 127 [1259], .fix false 129 [1260], .fix false 131 [1275],
     .fix false 133 [1276], .fix false 135 [1277], .fix false 137 [1278], .fix false 139 [1279],
     .fix false 141 [1294], .fix false 143 [1295], .fix false 145 [1296], .fix false 147 [1297],
     .fix false 149 [1298], .fix false 151 [1313], .fix false 153 [1314], .fix false 155 [1315],
     .fix false 157 [1316], .fix false 159 [1317], .fix false 161 [1332], .fix false 163 [1333],
     .fix false 165 [1334], .fix false 167 [1335], .fix false 169 [1336]],
   [.m2 true 101 102 1223, .m2 true 103 104 1224, .m2 true 105 106 1225, .m2 true 107 108 1226,
     .m2 true 111 112 1242, .m2 true 113 114 1243, .m2 true 115 116 1244, .m2 true 117 118 1245,
     .m2 true 121 122 1261, .m2 true 123 124 1262, .m2 true 125 126 1263, .m2 true 127 128 1264,
     .m2 true 131 132 1280, .m2 true 133 134 1281, .m2 true 135 136 1282, .m2 true 137 138 1283,
     .m2 true 141 142 1299, .m2 true 143 144 1300, .m2 true 145 146 1301, .m2 true 147 148 1302,
     .m2 true 151 152 1318, .m2 true 153 154 1319, .m2 true 155 156 1320, .m2 true 157 158 1321,
     .m2 true 161 162 1337, .m2 true 163 164 1338, .m2 true 165 166 1339, .m2 true 167 168 1340],
   [.fix false 102 [1223], .fix false 103 [1223], .fix false 104 [1223, 1224], .fix false 105
     [1223, 1224], .fix false 106 [1223, 1224, 1225], .fix false 107 [1223, 1224, 1225], .fix
     false 108 [1223, 1224, 1225, 1226], .fix false 109 [1223, 1224, 1225, 1226], .fix false 112
     [1242], .fix false 113 [1242], .fix false 114 [1242, 1243], .fix false 115 [1242, 1243],
     .fix false 116 [1242, 1243, 1244], .fix false 117 [1242, 1243, 1244], .fix false 118 [1242,
     1243, 1244, 1245], .fix false 119 [1242, 1243, 1244, 1245], .fix false 122 [1261], .fix
     false 123 [1261], .fix false 124 [1261, 1262], .fix false 125 [1261, 1262], .fix false 126
     [1261, 1262, 1263], .fix false 127 [1261, 1262, 1263], .fix false 128 [1261, 1262, 1263,
     1264], .fix false 129 [1261, 1262, 1263, 1264], .fix false 132 [1280], .fix false 133
     [1280], .fix false 134 [1280, 1281], .fix false 135 [1280, 1281], .fix false 136 [1280,
     1281, 1282], .fix false 137 [1280, 1281, 1282], .fix false 138 [1280, 1281, 1282, 1283],
     .fix false 139 [1280, 1281, 1282, 1283], .fix false 142 [1299], .fix false 143 [1299], .fix
     false 144 [1299, 1300], .fix false 145 [1299, 1300], .fix false 146 [1299, 1300, 1301],
     .fix false 147 [1299, 1300, 1301], .fix false 148 [1299, 1300, 1301, 1302], .fix false 149
     [1299, 1300, 1301, 1302], .fix false 152 [1318], .fix false 153 [1318], .fix false 154
     [1318, 1319], .fix false 155 [1318, 1319], .fix false 156 [1318, 1319, 1320], .fix false
     157 [1318, 1319, 1320], .fix false 158 [1318, 1319, 1320, 1321], .fix false 159 [1318,
     1319, 1320, 1321], .fix false 162 [1337], .fix false 163 [1337], .fix false 164 [1337,
     1338], .fix false 165 [1337, 1338], .fix false 166 [1337, 1338, 1339], .fix false 167
     [1337, 1338, 1339], .fix false 168 [1337, 1338, 1339, 1340], .fix false 169 [1337, 1338,
     1339, 1340]],
   [.cx 107 79, .cx 0 100, .cx 2 102, .cx 4 104, .cx 6 106, .cx 117 82, .cx 7 110, .cx 9 112,
     .cx 11 114, .cx 13 116, .cx 127 85, .cx 14 120, .cx 16 122, .cx 18 124, .cx 20 126, .cx 137
     88, .cx 21 130, .cx 23 132, .cx 25 134, .cx 27 136, .cx 147 91, .cx 28 140, .cx 30 142, .cx
     32 144, .cx 34 146, .cx 157 94, .cx 35 150, .cx 37 152, .cx 39 154, .cx 41 156, .cx 167 97,
     .cx 42 160, .cx 44 162, .cx 46 164, .cx 48 166],
   [.m1 true 107 1227, .m1 false 100 1228, .m1 false 101 1229, .m1 false 102 1230, .m1 false 103
     1231, .m1 false 104 1232, .m1 false 105 1233, .m1 false 106 1234, .m1 false 108 1235, .m1
     false 109 1236, .m1 true 117 1246, .m1 false 110 1247, .m1 false 111 1248, .m1 false 112
     1249, .m1 false 113 1250, .m1 false 114 1251, .m1 false 115 1252, .m1 false 116 1253, .m1
     false 118 1254, .m1 false 119 1255, .m1 true 127 1265, .m1 false 120 1266, .m1 false 121
     1267, .m1 false 122 1268, .m1 false 123 1269, .m1 false 124 1270, .m1 false 125 1271, .m1
     false 126 1272, .m1 false 128 1273, .m1 false 129 1274, .m1 true 137 1284, .m1 false 130
     1285, .m1 false 131 1286, .m1 false 132 1287, .m1 false 133 1288, .m1 false 134 1289, .m1
     false 135 1290, .m1 false 136 1291, .m1 false 138 1292, .m1 false 139 1293, .m1 true 147
     1303, .m1 false 140 1304, .m1 false 141 1305, .m1 false 142 1306, .m1 false 143 1307, .m1
     false 144 1308, .m1 false 145 1309, .m1 false 146 1310, .m1 false 148 1311, .m1 false 149
     1312, .m1 true 157 1322, .m1 false 150 1323, .m1 false 151 1324, .m1 false 152 1325, .m1
     false 153 1326, .m1 false 154 1327, .m1 false 155 1328, .m1 false 156 1329, .m1 false 158
     1330, .m1 false 159 1331, .m1 true 167 1341, .m1 false 160 1342, .m1 false 161 1343, .m1
     false 162 1344, .m1 false 163 1345, .m1 false 164 1346, .m1 false 165 1347, .m1 false 166
     1348, .m1 false 168 1349, .m1 false 169 1350],
   [.fix true 79 [1228, 1229, 1230, 1231, 1232, 1233, 1234, 1235, 1236], .fix false 0 [1227],
     .fix false 2 [1227], .fix false 4 [1227], .fix false 6 [1227], .fix true 82 [1247, 1248,
     1249, 1250, 1251, 1252, 1253, 1254, 1255], .fix false 7 [1246], .fix false 9 [1246], .fix
     false 11 [1246], .fix false 13 [1246], .fix true 85 [1266, 1267, 1268, 1269, 1270, 1271,
     1272, 1273, 1274], .fix false 14 [1265], .fix false 16 [1265], .fix false 18 [1265], .fix
     false 20 [1265], .fix true 88 [1285, 1286, 1287, 1288, 1289, 1290, 1291, 1292, 1293], .fix
     false 21 [1284], .fix false 23 [1284], .fix false 25 [1284], .fix false 27 [1284], .fix
     true 91 [1304, 1305, 1306, 1307, 1308, 1309, 1310, 1311, 1312], .fix false 28 [1303], .fix
     false 30 [1303], .fix false 32 [1303], .fix false 34 [1303], .fix true 94 [1323, 1324,
     1325, 1326, 1327, 1328, 1329, 1330, 1331], .fix false 35 [1322], .fix false 37 [1322], .fix
     false 39 [1322], .fix false 41 [1322], .fix true 97 [1342, 1343, 1344, 1345, 1346, 1347,
     1348, 1349, 1350], .fix false 42 [1341], .fix false 44 [1341], .fix false 46 [1341], .fix
     false 48 [1341]],
   [.prep false 100, .prep false 101, .prep false 102, .prep false 103, .prep false 104, .prep
     false 105, .prep false 106, .prep false 107, .prep false 108, .prep false 109, .prep false
     110, .prep false 111, .prep false 112, .prep false 113, .prep false 114, .prep false 115,
     .prep false 116, .prep false 117, .prep false 118, .prep false 119, .prep false 120, .prep
     false 121, .prep false 122, .prep false 123, .prep false 124, .prep false 125, .prep false
     126, .prep false 127, .prep false 128, .prep false 129, .prep false 130, .prep false 131,
     .prep false 132, .prep false 133, .prep false 134, .prep false 135, .prep false 136, .prep
     false 137, .prep false 138, .prep false 139, .prep false 140, .prep false 141, .prep false
     142, .prep false 143, .prep false 144, .prep false 145, .prep false 146, .prep false 147,
     .prep false 148, .prep false 149, .prep false 150, .prep false 151, .prep false 152, .prep
     false 153, .prep false 154, .prep false 155, .prep false 156, .prep false 157, .prep false
     158, .prep false 159, .prep false 160, .prep false 161, .prep false 162, .prep false 163,
     .prep false 164, .prep false 165, .prep false 166, .prep false 167, .prep false 168, .prep
     false 169],
   [.m2 true 100 101 1351, .m2 true 102 103 1352, .m2 true 104 105 1353, .m2 true 106 107 1354,
     .m2 true 108 109 1355, .m2 true 110 111 1370, .m2 true 112 113 1371, .m2 true 114 115 1372,
     .m2 true 116 117 1373, .m2 true 118 119 1374, .m2 true 120 121 1389, .m2 true 122 123 1390,
     .m2 true 124 125 1391, .m2 true 126 127 1392, .m2 true 128 129 1393, .m2 true 130 131 1408,
     .m2 true 132 133 1409, .m2 true 134 135 1410, .m2 true 136 137 1411, .m2 true 138 139 1412,
     .m2 true 140 141 1427, .m2 true 142 143 1428, .m2 true 144 145 1429, .m2 true 146 147 1430,
     .m2 true 148 149 1431, .m2 true 150 151 1446, .m2 true 152 153 1447, .m2 true 154 155 1448,
     .m2 true 156 157 1449, .m2 true 158 159 1450, .m2 true 160 161 1465, .m2 true 162 163 1466,
     .m2 true 164 165 1467, .m2 true 166 167 1468, .m2 true 168 169 1469],
   [.fix false 101 [1351], .fix false 103 [1352], .fix false 105 [1353], .fix false 107 [1354],
     .fix false 109 [1355], .fix false 111 [1370], .fix false 113 [1371], .fix false 115 [1372],
     .fix false 117 [1373], .fix false 119 [1374], .fix false 121 [1389], .fix false 123 [1390],
     .fix false 125 [1391], .fix false 127 [1392], .fix false 129 [1393], .fix false 131 [1408],
     .fix false 133 [1409], .fix false 135 [1410], .fix false 137 [1411], .fix false 139 [1412],
     .fix false 141 [1427], .fix false 143 [1428], .fix false 145 [1429], .fix false 147 [1430],
     .fix false 149 [1431], .fix false 151 [1446], .fix false 153 [1447], .fix false 155 [1448],
     .fix false 157 [1449], .fix false 159 [1450], .fix false 161 [1465], .fix false 163 [1466],
     .fix false 165 [1467], .fix false 167 [1468], .fix false 169 [1469]],
   [.m2 true 101 102 1356, .m2 true 103 104 1357, .m2 true 105 106 1358, .m2 true 107 108 1359,
     .m2 true 111 112 1375, .m2 true 113 114 1376, .m2 true 115 116 1377, .m2 true 117 118 1378,
     .m2 true 121 122 1394, .m2 true 123 124 1395, .m2 true 125 126 1396, .m2 true 127 128 1397,
     .m2 true 131 132 1413, .m2 true 133 134 1414, .m2 true 135 136 1415, .m2 true 137 138 1416,
     .m2 true 141 142 1432, .m2 true 143 144 1433, .m2 true 145 146 1434, .m2 true 147 148 1435,
     .m2 true 151 152 1451, .m2 true 153 154 1452, .m2 true 155 156 1453, .m2 true 157 158 1454,
     .m2 true 161 162 1470, .m2 true 163 164 1471, .m2 true 165 166 1472, .m2 true 167 168 1473],
   [.fix false 102 [1356], .fix false 103 [1356], .fix false 104 [1356, 1357], .fix false 105
     [1356, 1357], .fix false 106 [1356, 1357, 1358], .fix false 107 [1356, 1357, 1358], .fix
     false 108 [1356, 1357, 1358, 1359], .fix false 109 [1356, 1357, 1358, 1359], .fix false 112
     [1375], .fix false 113 [1375], .fix false 114 [1375, 1376], .fix false 115 [1375, 1376],
     .fix false 116 [1375, 1376, 1377], .fix false 117 [1375, 1376, 1377], .fix false 118 [1375,
     1376, 1377, 1378], .fix false 119 [1375, 1376, 1377, 1378], .fix false 122 [1394], .fix
     false 123 [1394], .fix false 124 [1394, 1395], .fix false 125 [1394, 1395], .fix false 126
     [1394, 1395, 1396], .fix false 127 [1394, 1395, 1396], .fix false 128 [1394, 1395, 1396,
     1397], .fix false 129 [1394, 1395, 1396, 1397], .fix false 132 [1413], .fix false 133
     [1413], .fix false 134 [1413, 1414], .fix false 135 [1413, 1414], .fix false 136 [1413,
     1414, 1415], .fix false 137 [1413, 1414, 1415], .fix false 138 [1413, 1414, 1415, 1416],
     .fix false 139 [1413, 1414, 1415, 1416], .fix false 142 [1432], .fix false 143 [1432], .fix
     false 144 [1432, 1433], .fix false 145 [1432, 1433], .fix false 146 [1432, 1433, 1434],
     .fix false 147 [1432, 1433, 1434], .fix false 148 [1432, 1433, 1434, 1435], .fix false 149
     [1432, 1433, 1434, 1435], .fix false 152 [1451], .fix false 153 [1451], .fix false 154
     [1451, 1452], .fix false 155 [1451, 1452], .fix false 156 [1451, 1452, 1453], .fix false
     157 [1451, 1452, 1453], .fix false 158 [1451, 1452, 1453, 1454], .fix false 159 [1451,
     1452, 1453, 1454], .fix false 162 [1470], .fix false 163 [1470], .fix false 164 [1470,
     1471], .fix false 165 [1470, 1471], .fix false 166 [1470, 1471, 1472], .fix false 167
     [1470, 1471, 1472], .fix false 168 [1470, 1471, 1472, 1473], .fix false 169 [1470, 1471,
     1472, 1473]],
   [.cx 108 80, .cx 1 101, .cx 2 102, .cx 5 105, .cx 6 106, .cx 118 83, .cx 8 111, .cx 9 112,
     .cx 12 115, .cx 13 116, .cx 128 86, .cx 15 121, .cx 16 122, .cx 19 125, .cx 20 126, .cx 138
     89, .cx 22 131, .cx 23 132, .cx 26 135, .cx 27 136, .cx 148 92, .cx 29 141, .cx 30 142, .cx
     33 145, .cx 34 146, .cx 158 95, .cx 36 151, .cx 37 152, .cx 40 155, .cx 41 156, .cx 168 98,
     .cx 43 161, .cx 44 162, .cx 47 165, .cx 48 166],
   [.m1 true 108 1360, .m1 false 100 1361, .m1 false 101 1362, .m1 false 102 1363, .m1 false 103
     1364, .m1 false 104 1365, .m1 false 105 1366, .m1 false 106 1367, .m1 false 107 1368, .m1
     false 109 1369, .m1 true 118 1379, .m1 false 110 1380, .m1 false 111 1381, .m1 false 112
     1382, .m1 false 113 1383, .m1 false 114 1384, .m1 false 115 1385, .m1 false 116 1386, .m1
     false 117 1387, .m1 false 119 1388, .m1 true 128 1398, .m1 false 120 1399, .m1 false 121
     1400, .m1 false 122 1401, .m1 false 123 1402, .m1 false 124 1403, .m1 false 125 1404, .m1
     false 126 1405, .m1 false 127 1406, .m1 false 129 1407, .m1 true 138 1417, .m1 false 130
     1418, .m1 false 131 1419, .m1 false 132 1420, .m1 false 133 1421, .m1 false 134 1422, .m1
     false 135 1423, .m1 false 136 1424, .m1 false 137 1425, .m1 false 139 1426, .m1 true 148
     1436, .m1 false 140 1437, .m1 false 141 1438, .m1 false 142 1439, .m1 false 143 1440, .m1
     false 144 1441, .m1 false 145 1442, .m1 false 146 1443, .m1 false 147 1444, .m1 false 149
     1445, .m1 true 158 1455, .m1 false 150 1456, .m1 false 151 1457, .m1 false 152 1458, .m1
     false 153 1459, .m1 false 154 1460, .m1 false 155 1461, .m1 false 156 1462, .m1 false 157
     1463, .m1 false 159 1464, .m1 true 168 1474, .m1 false 160 1475, .m1 false 161 1476, .m1
     false 162 1477, .m1 false 163 1478, .m1 false 164 1479, .m1 false 165 1480, .m1 false 166
     1481, .m1 false 167 1482, .m1 false 169 1483],
   [.fix true 80 [1361, 1362, 1363, 1364, 1365, 1366, 1367, 1368, 1369], .fix false 1 [1360],
     .fix false 2 [1360], .fix false 5 [1360], .fix false 6 [1360], .fix true 83 [1380, 1381,
     1382, 1383, 1384, 1385, 1386, 1387, 1388], .fix false 8 [1379], .fix false 9 [1379], .fix
     false 12 [1379], .fix false 13 [1379], .fix true 86 [1399, 1400, 1401, 1402, 1403, 1404,
     1405, 1406, 1407], .fix false 15 [1398], .fix false 16 [1398], .fix false 19 [1398], .fix
     false 20 [1398], .fix true 89 [1418, 1419, 1420, 1421, 1422, 1423, 1424, 1425, 1426], .fix
     false 22 [1417], .fix false 23 [1417], .fix false 26 [1417], .fix false 27 [1417], .fix
     true 92 [1437, 1438, 1439, 1440, 1441, 1442, 1443, 1444, 1445], .fix false 29 [1436], .fix
     false 30 [1436], .fix false 33 [1436], .fix false 34 [1436], .fix true 95 [1456, 1457,
     1458, 1459, 1460, 1461, 1462, 1463, 1464], .fix false 36 [1455], .fix false 37 [1455], .fix
     false 40 [1455], .fix false 41 [1455], .fix true 98 [1475, 1476, 1477, 1478, 1479, 1480,
     1481, 1482, 1483], .fix false 43 [1474], .fix false 44 [1474], .fix false 47 [1474], .fix
     false 48 [1474]],
   [.prep false 100, .prep false 101, .prep false 102, .prep false 103, .prep false 104, .prep
     false 105, .prep false 106, .prep false 107, .prep false 108, .prep false 109, .prep false
     110, .prep false 111, .prep false 112, .prep false 113, .prep false 114, .prep false 115,
     .prep false 116, .prep false 117, .prep false 118, .prep false 119, .prep false 120, .prep
     false 121, .prep false 122, .prep false 123, .prep false 124, .prep false 125, .prep false
     126, .prep false 127, .prep false 128, .prep false 129, .prep false 130, .prep false 131,
     .prep false 132, .prep false 133, .prep false 134, .prep false 135, .prep false 136, .prep
     false 137, .prep false 138, .prep false 139, .prep false 140, .prep false 141, .prep false
     142, .prep false 143, .prep false 144, .prep false 145, .prep false 146, .prep false 147,
     .prep false 148, .prep false 149, .prep false 150, .prep false 151, .prep false 152, .prep
     false 153, .prep false 154, .prep false 155, .prep false 156, .prep false 157, .prep false
     158, .prep false 159, .prep false 160, .prep false 161, .prep false 162, .prep false 163,
     .prep false 164, .prep false 165, .prep false 166, .prep false 167, .prep false 168, .prep
     false 169],
   [.m2 true 100 101 1484, .m2 true 102 103 1485, .m2 true 104 105 1486, .m2 true 106 107 1487,
     .m2 true 108 109 1488, .m2 true 110 111 1503, .m2 true 112 113 1504, .m2 true 114 115 1505,
     .m2 true 116 117 1506, .m2 true 118 119 1507, .m2 true 120 121 1522, .m2 true 122 123 1523,
     .m2 true 124 125 1524, .m2 true 126 127 1525, .m2 true 128 129 1526, .m2 true 130 131 1541,
     .m2 true 132 133 1542, .m2 true 134 135 1543, .m2 true 136 137 1544, .m2 true 138 139 1545,
     .m2 true 140 141 1560, .m2 true 142 143 1561, .m2 true 144 145 1562, .m2 true 146 147 1563,
     .m2 true 148 149 1564, .m2 true 150 151 1579, .m2 true 152 153 1580, .m2 true 154 155 1581,
     .m2 true 156 157 1582, .m2 true 158 159 1583, .m2 true 160 161 1598, .m2 true 162 163 1599,
     .m2 true 164 165 1600, .m2 true 166 167 1601, .m2 true 168 169 1602],
   [.fix false 101 [1484], .fix false 103 [1485], .fix false 105 [1486], .fix false 107 [1487],
     .fix false 109 [1488], .fix false 111 [1503], .fix false 113 [1504], .fix false 115 [1505],
     .fix false 117 [1506], .fix false 119 [1507], .fix false 121 [1522], .fix false 123 [1523],
     .fix false 125 [1524], .fix false 127 [1525], .fix false 129 [1526], .fix false 131 [1541],
     .fix false 133 [1542], .fix false 135 [1543], .fix false 137 [1544], .fix false 139 [1545],
     .fix false 141 [1560], .fix false 143 [1561], .fix false 145 [1562], .fix false 147 [1563],
     .fix false 149 [1564], .fix false 151 [1579], .fix false 153 [1580], .fix false 155 [1581],
     .fix false 157 [1582], .fix false 159 [1583], .fix false 161 [1598], .fix false 163 [1599],
     .fix false 165 [1600], .fix false 167 [1601], .fix false 169 [1602]],
   [.m2 true 101 102 1489, .m2 true 103 104 1490, .m2 true 105 106 1491, .m2 true 107 108 1492,
     .m2 true 111 112 1508, .m2 true 113 114 1509, .m2 true 115 116 1510, .m2 true 117 118 1511,
     .m2 true 121 122 1527, .m2 true 123 124 1528, .m2 true 125 126 1529, .m2 true 127 128 1530,
     .m2 true 131 132 1546, .m2 true 133 134 1547, .m2 true 135 136 1548, .m2 true 137 138 1549,
     .m2 true 141 142 1565, .m2 true 143 144 1566, .m2 true 145 146 1567, .m2 true 147 148 1568,
     .m2 true 151 152 1584, .m2 true 153 154 1585, .m2 true 155 156 1586, .m2 true 157 158 1587,
     .m2 true 161 162 1603, .m2 true 163 164 1604, .m2 true 165 166 1605, .m2 true 167 168 1606],
   [.fix false 102 [1489], .fix false 103 [1489], .fix false 104 [1489, 1490], .fix false 105
     [1489, 1490], .fix false 106 [1489, 1490, 1491], .fix false 107 [1489, 1490, 1491], .fix
     false 108 [1489, 1490, 1491, 1492], .fix false 109 [1489, 1490, 1491, 1492], .fix false 112
     [1508], .fix false 113 [1508], .fix false 114 [1508, 1509], .fix false 115 [1508, 1509],
     .fix false 116 [1508, 1509, 1510], .fix false 117 [1508, 1509, 1510], .fix false 118 [1508,
     1509, 1510, 1511], .fix false 119 [1508, 1509, 1510, 1511], .fix false 122 [1527], .fix
     false 123 [1527], .fix false 124 [1527, 1528], .fix false 125 [1527, 1528], .fix false 126
     [1527, 1528, 1529], .fix false 127 [1527, 1528, 1529], .fix false 128 [1527, 1528, 1529,
     1530], .fix false 129 [1527, 1528, 1529, 1530], .fix false 132 [1546], .fix false 133
     [1546], .fix false 134 [1546, 1547], .fix false 135 [1546, 1547], .fix false 136 [1546,
     1547, 1548], .fix false 137 [1546, 1547, 1548], .fix false 138 [1546, 1547, 1548, 1549],
     .fix false 139 [1546, 1547, 1548, 1549], .fix false 142 [1565], .fix false 143 [1565], .fix
     false 144 [1565, 1566], .fix false 145 [1565, 1566], .fix false 146 [1565, 1566, 1567],
     .fix false 147 [1565, 1566, 1567], .fix false 148 [1565, 1566, 1567, 1568], .fix false 149
     [1565, 1566, 1567, 1568], .fix false 152 [1584], .fix false 153 [1584], .fix false 154
     [1584, 1585], .fix false 155 [1584, 1585], .fix false 156 [1584, 1585, 1586], .fix false
     157 [1584, 1585, 1586], .fix false 158 [1584, 1585, 1586, 1587], .fix false 159 [1584,
     1585, 1586, 1587], .fix false 162 [1603], .fix false 163 [1603], .fix false 164 [1603,
     1604], .fix false 165 [1603, 1604], .fix false 166 [1603, 1604, 1605], .fix false 167
     [1603, 1604, 1605], .fix false 168 [1603, 1604, 1605, 1606], .fix false 169 [1603, 1604,
     1605, 1606]]]

/-- Layers 160 to 163 of the circuit. -/
def prog8 : List (List Gate) :=
  [[.cx 109 81, .cx 3 103, .cx 4 104, .cx 5 105, .cx 6 106, .cx 119 84, .cx 10 113, .cx 11 114,
     .cx 12 115, .cx 13 116, .cx 129 87, .cx 17 123, .cx 18 124, .cx 19 125, .cx 20 126, .cx 139
     90, .cx 24 133, .cx 25 134, .cx 26 135, .cx 27 136, .cx 149 93, .cx 31 143, .cx 32 144, .cx
     33 145, .cx 34 146, .cx 159 96, .cx 38 153, .cx 39 154, .cx 40 155, .cx 41 156, .cx 169 99,
     .cx 45 163, .cx 46 164, .cx 47 165, .cx 48 166],
   [.m1 true 109 1493, .m1 false 100 1494, .m1 false 101 1495, .m1 false 102 1496, .m1 false 103
     1497, .m1 false 104 1498, .m1 false 105 1499, .m1 false 106 1500, .m1 false 107 1501, .m1
     false 108 1502, .m1 true 119 1512, .m1 false 110 1513, .m1 false 111 1514, .m1 false 112
     1515, .m1 false 113 1516, .m1 false 114 1517, .m1 false 115 1518, .m1 false 116 1519, .m1
     false 117 1520, .m1 false 118 1521, .m1 true 129 1531, .m1 false 120 1532, .m1 false 121
     1533, .m1 false 122 1534, .m1 false 123 1535, .m1 false 124 1536, .m1 false 125 1537, .m1
     false 126 1538, .m1 false 127 1539, .m1 false 128 1540, .m1 true 139 1550, .m1 false 130
     1551, .m1 false 131 1552, .m1 false 132 1553, .m1 false 133 1554, .m1 false 134 1555, .m1
     false 135 1556, .m1 false 136 1557, .m1 false 137 1558, .m1 false 138 1559, .m1 true 149
     1569, .m1 false 140 1570, .m1 false 141 1571, .m1 false 142 1572, .m1 false 143 1573, .m1
     false 144 1574, .m1 false 145 1575, .m1 false 146 1576, .m1 false 147 1577, .m1 false 148
     1578, .m1 true 159 1588, .m1 false 150 1589, .m1 false 151 1590, .m1 false 152 1591, .m1
     false 153 1592, .m1 false 154 1593, .m1 false 155 1594, .m1 false 156 1595, .m1 false 157
     1596, .m1 false 158 1597, .m1 true 169 1607, .m1 false 160 1608, .m1 false 161 1609, .m1
     false 162 1610, .m1 false 163 1611, .m1 false 164 1612, .m1 false 165 1613, .m1 false 166
     1614, .m1 false 167 1615, .m1 false 168 1616],
   [.fix true 81 [1494, 1495, 1496, 1497, 1498, 1499, 1500, 1501, 1502], .fix false 3 [1493],
     .fix false 4 [1493], .fix false 5 [1493], .fix false 6 [1493], .fix true 84 [1513, 1514,
     1515, 1516, 1517, 1518, 1519, 1520, 1521], .fix false 10 [1512], .fix false 11 [1512], .fix
     false 12 [1512], .fix false 13 [1512], .fix true 87 [1532, 1533, 1534, 1535, 1536, 1537,
     1538, 1539, 1540], .fix false 17 [1531], .fix false 18 [1531], .fix false 19 [1531], .fix
     false 20 [1531], .fix true 90 [1551, 1552, 1553, 1554, 1555, 1556, 1557, 1558, 1559], .fix
     false 24 [1550], .fix false 25 [1550], .fix false 26 [1550], .fix false 27 [1550], .fix
     true 93 [1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578], .fix false 31 [1569], .fix
     false 32 [1569], .fix false 33 [1569], .fix false 34 [1569], .fix true 96 [1589, 1590,
     1591, 1592, 1593, 1594, 1595, 1596, 1597], .fix false 38 [1588], .fix false 39 [1588], .fix
     false 40 [1588], .fix false 41 [1588], .fix true 99 [1608, 1609, 1610, 1611, 1612, 1613,
     1614, 1615, 1616], .fix false 45 [1607], .fix false 46 [1607], .fix false 47 [1607], .fix
     false 48 [1607]],
   [.m1 false 79 1617, .m1 false 80 1618, .m1 false 81 1619, .m1 false 82 1620, .m1 false 83
     1621, .m1 false 84 1622, .m1 false 85 1623, .m1 false 86 1624, .m1 false 87 1625, .m1 false
     88 1626, .m1 false 89 1627, .m1 false 90 1628, .m1 false 91 1629, .m1 false 92 1630, .m1
     false 93 1631, .m1 false 94 1632, .m1 false 95 1633, .m1 false 96 1634, .m1 false 97 1635,
     .m1 false 98 1636, .m1 false 99 1637]]

/-- The circuit. -/
def prog : List (List Gate) :=
  prog0 ++ prog1 ++ prog2 ++ prog3 ++ prog4 ++ prog5 ++ prog6 ++ prog7 ++
    prog8

/-- The archived matrices are those of the formula. -/
lemma checks : (∀ j : Fin (3 * 7 + 7 * 3), hgpKind 7 j = Nat.beq (hx.getD j 0) 0) ∧
    ∀ (j : Fin (3 * 7 + 7 * 3)) q, hgpRow 7 j q =
      vecOf (fun q => gridCoding7.enc (hgpPos 7 q)) (hx.getD j 0 ||| hz.getD j 0) q := by
  decide +kernel

lemma ranks : rankN 58 hz + rankN 58 gx = 58 ∧ rankN 58 hx + rankN 58 gz = 58 := by decide +kernel

lemma run : runCheck (gridE 7) 200 58 1638 37 (37 + (3 * 7 + 7 * 3)) hx hz regs gx gz prog = true := by
  decide +kernel

lemma counts : (prog.countP fun l => l.any Gate.isCx) = 20 ∧
    (prog.countP fun l => l.any Gate.isTwo) = 60 ∧ prog.length = 164 := by decide +kernel

/-- **The hypergraph product code `[[58,16]]` on the grid with attached qubits.** -/
theorem row (σ : Fin (3 * 7 + 7 * 3) → ZMod 2) :
    TableRow (attachedGrid 10) (hgpPos 7) (hgpS 7 σ) 58 16 200 7 11 20 60 164 := by
  have hs : ∀ i : Fin 58, ∃ q, gridCoding7.enc (hgpPos 7 q) = i := by decide +kernel
  have h := grid_row 7 (Or.inr rfl) (n := 58) gridCoding7 (by norm_num) (by decide +kernel)
    (fun i hi => hs ⟨i, hi⟩) gridE7 hx hz regs gx gz rfl rfl (by decide +kernel) checks.1 checks.2
    (by decide +kernel) ranks run hgp_seven_indep.2 hgp_seven_parameters.1 hgp_seven_parameters.2.1 σ
  rw [counts.1, counts.2.1, counts.2.2] at h
  exact h

end C3.Grid58
