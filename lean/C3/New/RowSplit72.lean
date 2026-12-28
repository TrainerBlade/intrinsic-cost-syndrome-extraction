import C3.New.RowBb72
/-!
# The bivariate bicycle code `[[72,12]]` with two more ancilla qubits for every vertex

Data of `evidence/finite-evidence/circuits/published-circuit-study/results/bb72-proxy/`:

* `definition.json`, SHA-256
  `f15992ae831ec92ab06e1861cecd547ed6ec96e69d3a60b6a99f5eb62dfa39ad`
* `source-schedule.json`, SHA-256
  `01efab7fe1fd626af328884c26775fd5128b0ced542a6b9ebac1c4e904cfb952`
* `cut-certificate.json`, SHA-256
  `749d00169712a601096172a76f05c107bbac752377f87810e01ffc7cfb658a6d`

Every vertex of the Tanner graph has six neighbors, and each of its two ancilla sites takes three of
them: for a data qubit one takes the `X` checks and the other the `Z` checks, for a check qubit one
takes the data qubits of the first block and the other those of the second block (`side`).
-/

namespace C3.Split72

open IntrinsicCutCost

/-- The circuit. -/
def prog : List (List Gate) :=
  [[.prep true 72, .prep true 73, .prep true 74, .prep true 75, .prep true 76, .prep true 77,
     .prep true 78, .prep true 79, .prep true 80, .prep true 81, .prep true 82, .prep true 83,
     .prep true 84, .prep true 85, .prep true 86, .prep true 87, .prep true 88, .prep true 89,
     .prep true 90, .prep true 91, .prep true 92, .prep true 93, .prep true 94, .prep true 95,
     .prep true 96, .prep true 97, .prep true 98, .prep true 99, .prep true 100, .prep true 101,
     .prep true 102, .prep true 103, .prep true 104, .prep true 105, .prep true 106, .prep true
     107, .prep false 108, .prep false 109, .prep false 110, .prep false 111, .prep false 112,
     .prep false 113, .prep false 114, .prep false 115, .prep false 116, .prep false 117, .prep
     false 118, .prep false 119, .prep false 120, .prep false 121, .prep false 122, .prep false
     123, .prep false 124, .prep false 125, .prep false 126, .prep false 127, .prep false 128,
     .prep false 129, .prep false 130, .prep false 131, .prep false 132, .prep false 133, .prep
     false 134, .prep false 135, .prep false 136, .prep false 137, .prep false 138, .prep false
     139, .prep false 140, .prep false 141, .prep false 142, .prep false 143, .prep false 144,
     .prep false 145, .prep false 146, .prep false 147, .prep false 148, .prep false 149, .prep
     false 150, .prep false 151, .prep false 152, .prep false 153, .prep false 154, .prep false
     155, .prep false 156, .prep false 157, .prep false 158, .prep false 159, .prep false 160,
     .prep false 161, .prep false 162, .prep false 163, .prep false 164, .prep false 165, .prep
     false 166, .prep false 167, .prep false 168, .prep false 169, .prep false 170, .prep false
     171, .prep false 172, .prep false 173, .prep false 174, .prep false 175, .prep false 176,
     .prep false 177, .prep false 178, .prep false 179, .prep false 180, .prep false 181, .prep
     false 182, .prep false 183, .prep false 184, .prep false 185, .prep false 186, .prep false
     187, .prep false 188, .prep false 189, .prep false 190, .prep false 191, .prep false 192,
     .prep false 193, .prep false 194, .prep false 195, .prep false 196, .prep false 197, .prep
     false 198, .prep false 199, .prep false 200, .prep false 201, .prep false 202, .prep false
     203, .prep false 204, .prep false 205, .prep false 206, .prep false 207, .prep false 208,
     .prep false 209, .prep false 210, .prep false 211, .prep false 212, .prep false 213, .prep
     false 214, .prep false 215, .prep false 216, .prep false 217, .prep false 218, .prep false
     219, .prep false 220, .prep false 221, .prep false 222, .prep false 223, .prep false 224,
     .prep false 225, .prep false 226, .prep false 227, .prep false 228, .prep false 229, .prep
     false 230, .prep false 231, .prep false 232, .prep false 233, .prep false 234, .prep false
     235, .prep false 236, .prep false 237, .prep false 238, .prep false 239, .prep false 240,
     .prep false 241, .prep false 242, .prep false 243, .prep false 244, .prep false 245, .prep
     false 246, .prep false 247, .prep false 248, .prep false 249, .prep false 250, .prep false
     251, .prep false 252, .prep false 253, .prep false 254, .prep false 255, .prep false 256,
     .prep false 257, .prep false 258, .prep false 259, .prep false 260, .prep false 261, .prep
     false 262, .prep false 263, .prep false 264, .prep false 265, .prep false 266, .prep false
     267, .prep false 268, .prep false 269, .prep false 270, .prep false 271, .prep false 272,
     .prep false 273, .prep false 274, .prep false 275, .prep false 276, .prep false 277, .prep
     false 278, .prep false 279, .prep false 280, .prep false 281, .prep false 282, .prep false
     283, .prep false 284, .prep false 285, .prep false 286, .prep false 287, .prep false 288,
     .prep false 289, .prep false 290, .prep false 291, .prep false 292, .prep false 293, .prep
     false 294, .prep false 295, .prep false 296, .prep false 297, .prep false 298, .prep false
     299, .prep false 300, .prep false 301, .prep false 302, .prep false 303, .prep false 304,
     .prep false 305, .prep false 306, .prep false 307, .prep false 308, .prep false 309, .prep
     false 310, .prep false 311, .prep false 312, .prep false 313, .prep false 314, .prep false
     315, .prep false 316, .prep false 317, .prep false 318, .prep false 319, .prep false 320,
     .prep false 321, .prep false 322, .prep false 323, .prep false 324, .prep false 325, .prep
     false 326, .prep false 327, .prep false 328, .prep false 329, .prep false 330, .prep false
     331, .prep false 332, .prep false 333, .prep false 334, .prep false 335, .prep false 336,
     .prep false 337, .prep false 338, .prep false 339, .prep false 340, .prep false 341, .prep
     false 342, .prep false 343, .prep false 344, .prep false 345, .prep false 346, .prep false
     347, .prep false 348, .prep false 349, .prep false 350, .prep false 351, .prep false 352,
     .prep false 353, .prep false 354, .prep false 355, .prep false 356, .prep false 357, .prep
     false 358, .prep false 359, .prep false 360, .prep false 361, .prep false 362, .prep false
     363, .prep false 364, .prep false 365, .prep false 366, .prep false 367, .prep false 368,
     .prep false 369, .prep false 370, .prep false 371, .prep false 372, .prep false 373, .prep
     false 374, .prep false 375, .prep false 376, .prep false 377, .prep false 378, .prep false
     379, .prep false 380, .prep false 381, .prep false 382, .prep false 383, .prep false 384,
     .prep false 385, .prep false 386, .prep false 387, .prep false 388, .prep false 389, .prep
     false 390, .prep false 391, .prep false 392, .prep false 393, .prep false 394, .prep false
     395, .prep false 396, .prep false 397, .prep false 398, .prep false 399, .prep false 400,
     .prep false 401, .prep false 402, .prep false 403, .prep false 404, .prep false 405, .prep
     false 406, .prep false 407, .prep false 408, .prep false 409, .prep false 410, .prep false
     411, .prep false 412, .prep false 413, .prep false 414, .prep false 415, .prep false 416,
     .prep false 417, .prep false 418, .prep false 419, .prep false 420, .prep false 421, .prep
     false 422, .prep false 423, .prep false 424, .prep false 425, .prep false 426, .prep false
     427, .prep false 428, .prep false 429, .prep false 430, .prep false 431],
   [.cx 39 223, .cx 40 225, .cx 41 227, .cx 36 217, .cx 37 219, .cx 38 221, .cx 45 235, .cx 46
     237, .cx 47 239, .cx 42 229, .cx 43 231, .cx 44 233, .cx 51 247, .cx 52 249, .cx 53 251,
     .cx 48 241, .cx 49 243, .cx 50 245, .cx 57 259, .cx 58 261, .cx 59 263, .cx 54 253, .cx 55
     255, .cx 56 257, .cx 63 271, .cx 64 273, .cx 65 275, .cx 60 265, .cx 61 267, .cx 62 269,
     .cx 69 283, .cx 70 285, .cx 71 287, .cx 66 277, .cx 67 279, .cx 68 281],
   [.cx 223 361, .cx 225 363, .cx 227 365, .cx 217 367, .cx 219 369, .cx 221 371, .cx 235 373,
     .cx 237 375, .cx 239 377, .cx 229 379, .cx 231 381, .cx 233 383, .cx 247 385, .cx 249 387,
     .cx 251 389, .cx 241 391, .cx 243 393, .cx 245 395, .cx 259 397, .cx 261 399, .cx 263 401,
     .cx 253 403, .cx 255 405, .cx 257 407, .cx 271 409, .cx 273 411, .cx 275 413, .cx 265 415,
     .cx 267 417, .cx 269 419, .cx 283 421, .cx 285 423, .cx 287 425, .cx 277 427, .cx 279 429,
     .cx 281 431],
   [.cx 361 108, .cx 363 109, .cx 365 110, .cx 367 111, .cx 369 112, .cx 371 113, .cx 373 114,
     .cx 375 115, .cx 377 116, .cx 379 117, .cx 381 118, .cx 383 119, .cx 385 120, .cx 387 121,
     .cx 389 122, .cx 391 123, .cx 393 124, .cx 395 125, .cx 397 126, .cx 399 127, .cx 401 128,
     .cx 403 129, .cx 405 130, .cx 407 131, .cx 409 132, .cx 411 133, .cx 413 134, .cx 415 135,
     .cx 417 136, .cx 419 137, .cx 421 138, .cx 423 139, .cx 425 140, .cx 427 141, .cx 429 142,
     .cx 431 143],
   [.cx 223 361, .cx 225 363, .cx 227 365, .cx 217 367, .cx 219 369, .cx 221 371, .cx 235 373,
     .cx 237 375, .cx 239 377, .cx 229 379, .cx 231 381, .cx 233 383, .cx 247 385, .cx 249 387,
     .cx 251 389, .cx 241 391, .cx 243 393, .cx 245 395, .cx 259 397, .cx 261 399, .cx 263 401,
     .cx 253 403, .cx 255 405, .cx 257 407, .cx 271 409, .cx 273 411, .cx 275 413, .cx 265 415,
     .cx 267 417, .cx 269 419, .cx 283 421, .cx 285 423, .cx 287 425, .cx 277 427, .cx 279 429,
     .cx 281 431],
   [.cx 39 223, .cx 40 225, .cx 41 227, .cx 36 217, .cx 37 219, .cx 38 221, .cx 45 235, .cx 46
     237, .cx 47 239, .cx 42 229, .cx 43 231, .cx 44 233, .cx 51 247, .cx 52 249, .cx 53 251,
     .cx 48 241, .cx 49 243, .cx 50 245, .cx 57 259, .cx 58 261, .cx 59 263, .cx 54 253, .cx 55
     255, .cx 56 257, .cx 63 271, .cx 64 273, .cx 65 275, .cx 60 265, .cx 61 267, .cx 62 269,
     .cx 69 283, .cx 70 285, .cx 71 287, .cx 66 277, .cx 67 279, .cx 68 281],
   [.cx 72 288, .cx 73 290, .cx 74 292, .cx 75 294, .cx 76 296, .cx 77 298, .cx 78 300, .cx 79
     302, .cx 80 304, .cx 81 306, .cx 82 308, .cx 83 310, .cx 84 312, .cx 85 314, .cx 86 316,
     .cx 87 318, .cx 88 320, .cx 89 322, .cx 90 324, .cx 91 326, .cx 92 328, .cx 93 330, .cx 94
     332, .cx 95 334, .cx 96 336, .cx 97 338, .cx 98 340, .cx 99 342, .cx 100 344, .cx 101 346,
     .cx 102 348, .cx 103 350, .cx 104 352, .cx 105 354, .cx 106 356, .cx 107 358, .cx 60 265,
     .cx 61 267, .cx 62 269, .cx 63 271, .cx 64 273, .cx 65 275, .cx 66 277, .cx 67 279, .cx 68
     281, .cx 69 283, .cx 70 285, .cx 71 287, .cx 36 217, .cx 37 219, .cx 38 221, .cx 39 223,
     .cx 40 225, .cx 41 227, .cx 42 229, .cx 43 231, .cx 44 233, .cx 45 235, .cx 46 237, .cx 47
     239, .cx 48 241, .cx 49 243, .cx 50 245, .cx 51 247, .cx 52 249, .cx 53 251, .cx 54 253,
     .cx 55 255, .cx 56 257, .cx 57 259, .cx 58 261, .cx 59 263],
   [.cx 288 156, .cx 290 158, .cx 292 160, .cx 294 162, .cx 296 164, .cx 298 166, .cx 300 168,
     .cx 302 170, .cx 304 172, .cx 306 174, .cx 308 176, .cx 310 178, .cx 312 180, .cx 314 182,
     .cx 316 184, .cx 318 186, .cx 320 188, .cx 322 190, .cx 324 192, .cx 326 194, .cx 328 196,
     .cx 330 198, .cx 332 200, .cx 334 202, .cx 336 204, .cx 338 206, .cx 340 208, .cx 342 210,
     .cx 344 212, .cx 346 214, .cx 348 144, .cx 350 146, .cx 352 148, .cx 354 150, .cx 356 152,
     .cx 358 154, .cx 265 361, .cx 267 363, .cx 269 365, .cx 271 367, .cx 273 369, .cx 275 371,
     .cx 277 373, .cx 279 375, .cx 281 377, .cx 283 379, .cx 285 381, .cx 287 383, .cx 217 385,
     .cx 219 387, .cx 221 389, .cx 223 391, .cx 225 393, .cx 227 395, .cx 229 397, .cx 231 399,
     .cx 233 401, .cx 235 403, .cx 237 405, .cx 239 407, .cx 241 409, .cx 243 411, .cx 245 413,
     .cx 247 415, .cx 249 417, .cx 251 419, .cx 253 421, .cx 255 423, .cx 257 425, .cx 259 427,
     .cx 261 429, .cx 263 431],
   [.cx 156 6, .cx 158 7, .cx 160 8, .cx 162 9, .cx 164 10, .cx 166 11, .cx 168 12, .cx 170 13,
     .cx 172 14, .cx 174 15, .cx 176 16, .cx 178 17, .cx 180 18, .cx 182 19, .cx 184 20, .cx 186
     21, .cx 188 22, .cx 190 23, .cx 192 24, .cx 194 25, .cx 196 26, .cx 198 27, .cx 200 28, .cx
     202 29, .cx 204 30, .cx 206 31, .cx 208 32, .cx 210 33, .cx 212 34, .cx 214 35, .cx 144 0,
     .cx 146 1, .cx 148 2, .cx 150 3, .cx 152 4, .cx 154 5, .cx 361 108, .cx 363 109, .cx 365
     110, .cx 367 111, .cx 369 112, .cx 371 113, .cx 373 114, .cx 375 115, .cx 377 116, .cx 379
     117, .cx 381 118, .cx 383 119, .cx 385 120, .cx 387 121, .cx 389 122, .cx 391 123, .cx 393
     124, .cx 395 125, .cx 397 126, .cx 399 127, .cx 401 128, .cx 403 129, .cx 405 130, .cx 407
     131, .cx 409 132, .cx 411 133, .cx 413 134, .cx 415 135, .cx 417 136, .cx 419 137, .cx 421
     138, .cx 423 139, .cx 425 140, .cx 427 141, .cx 429 142, .cx 431 143],
   [.cx 288 156, .cx 290 158, .cx 292 160, .cx 294 162, .cx 296 164, .cx 298 166, .cx 300 168,
     .cx 302 170, .cx 304 172, .cx 306 174, .cx 308 176, .cx 310 178, .cx 312 180, .cx 314 182,
     .cx 316 184, .cx 318 186, .cx 320 188, .cx 322 190, .cx 324 192, .cx 326 194, .cx 328 196,
     .cx 330 198, .cx 332 200, .cx 334 202, .cx 336 204, .cx 338 206, .cx 340 208, .cx 342 210,
     .cx 344 212, .cx 346 214, .cx 348 144, .cx 350 146, .cx 352 148, .cx 354 150, .cx 356 152,
     .cx 358 154, .cx 265 361, .cx 267 363, .cx 269 365, .cx 271 367, .cx 273 369, .cx 275 371,
     .cx 277 373, .cx 279 375, .cx 281 377, .cx 283 379, .cx 285 381, .cx 287 383, .cx 217 385,
     .cx 219 387, .cx 221 389, .cx 223 391, .cx 225 393, .cx 227 395, .cx 229 397, .cx 231 399,
     .cx 233 401, .cx 235 403, .cx 237 405, .cx 239 407, .cx 241 409, .cx 243 411, .cx 245 413,
     .cx 247 415, .cx 249 417, .cx 251 419, .cx 253 421, .cx 255 423, .cx 257 425, .cx 259 427,
     .cx 261 429, .cx 263 431],
   [.cx 72 288, .cx 73 290, .cx 74 292, .cx 75 294, .cx 76 296, .cx 77 298, .cx 78 300, .cx 79
     302, .cx 80 304, .cx 81 306, .cx 82 308, .cx 83 310, .cx 84 312, .cx 85 314, .cx 86 316,
     .cx 87 318, .cx 88 320, .cx 89 322, .cx 90 324, .cx 91 326, .cx 92 328, .cx 93 330, .cx 94
     332, .cx 95 334, .cx 96 336, .cx 97 338, .cx 98 340, .cx 99 342, .cx 100 344, .cx 101 346,
     .cx 102 348, .cx 103 350, .cx 104 352, .cx 105 354, .cx 106 356, .cx 107 358, .cx 60 265,
     .cx 61 267, .cx 62 269, .cx 63 271, .cx 64 273, .cx 65 275, .cx 66 277, .cx 67 279, .cx 68
     281, .cx 69 283, .cx 70 285, .cx 71 287, .cx 36 217, .cx 37 219, .cx 38 221, .cx 39 223,
     .cx 40 225, .cx 41 227, .cx 42 229, .cx 43 231, .cx 44 233, .cx 45 235, .cx 46 237, .cx 47
     239, .cx 48 241, .cx 49 243, .cx 50 245, .cx 51 247, .cx 52 249, .cx 53 251, .cx 54 253,
     .cx 55 255, .cx 56 257, .cx 57 259, .cx 58 261, .cx 59 263],
   [.cx 72 289, .cx 73 291, .cx 74 293, .cx 75 295, .cx 76 297, .cx 77 299, .cx 78 301, .cx 79
     303, .cx 80 305, .cx 81 307, .cx 82 309, .cx 83 311, .cx 84 313, .cx 85 315, .cx 86 317,
     .cx 87 319, .cx 88 321, .cx 89 323, .cx 90 325, .cx 91 327, .cx 92 329, .cx 93 331, .cx 94
     333, .cx 95 335, .cx 96 337, .cx 97 339, .cx 98 341, .cx 99 343, .cx 100 345, .cx 101 347,
     .cx 102 349, .cx 103 351, .cx 104 353, .cx 105 355, .cx 106 357, .cx 107 359, .cx 18 181,
     .cx 19 183, .cx 20 185, .cx 21 187, .cx 22 189, .cx 23 191, .cx 24 193, .cx 25 195, .cx 26
     197, .cx 27 199, .cx 28 201, .cx 29 203, .cx 30 205, .cx 31 207, .cx 32 209, .cx 33 211,
     .cx 34 213, .cx 35 215, .cx 0 145, .cx 1 147, .cx 2 149, .cx 3 151, .cx 4 153, .cx 5 155,
     .cx 6 157, .cx 7 159, .cx 8 161, .cx 9 163, .cx 10 165, .cx 11 167, .cx 12 169, .cx 13 171,
     .cx 14 173, .cx 15 175, .cx 16 177, .cx 17 179],
   [.cx 289 218, .cx 291 220, .cx 293 222, .cx 295 224, .cx 297 226, .cx 299 216, .cx 301 230,
     .cx 303 232, .cx 305 234, .cx 307 236, .cx 309 238, .cx 311 228, .cx 313 242, .cx 315 244,
     .cx 317 246, .cx 319 248, .cx 321 250, .cx 323 240, .cx 325 254, .cx 327 256, .cx 329 258,
     .cx 331 260, .cx 333 262, .cx 335 252, .cx 337 266, .cx 339 268, .cx 341 270, .cx 343 272,
     .cx 345 274, .cx 347 264, .cx 349 278, .cx 351 280, .cx 353 282, .cx 355 284, .cx 357 286,
     .cx 359 276, .cx 181 360, .cx 183 362, .cx 185 364, .cx 187 366, .cx 189 368, .cx 191 370,
     .cx 193 372, .cx 195 374, .cx 197 376, .cx 199 378, .cx 201 380, .cx 203 382, .cx 205 384,
     .cx 207 386, .cx 209 388, .cx 211 390, .cx 213 392, .cx 215 394, .cx 145 396, .cx 147 398,
     .cx 149 400, .cx 151 402, .cx 153 404, .cx 155 406, .cx 157 408, .cx 159 410, .cx 161 412,
     .cx 163 414, .cx 165 416, .cx 167 418, .cx 169 420, .cx 171 422, .cx 173 424, .cx 175 426,
     .cx 177 428, .cx 179 430],
   [.cx 218 37, .cx 220 38, .cx 222 39, .cx 224 40, .cx 226 41, .cx 216 36, .cx 230 43, .cx 232
     44, .cx 234 45, .cx 236 46, .cx 238 47, .cx 228 42, .cx 242 49, .cx 244 50, .cx 246 51, .cx
     248 52, .cx 250 53, .cx 240 48, .cx 254 55, .cx 256 56, .cx 258 57, .cx 260 58, .cx 262 59,
     .cx 252 54, .cx 266 61, .cx 268 62, .cx 270 63, .cx 272 64, .cx 274 65, .cx 264 60, .cx 278
     67, .cx 280 68, .cx 282 69, .cx 284 70, .cx 286 71, .cx 276 66, .cx 360 108, .cx 362 109,
     .cx 364 110, .cx 366 111, .cx 368 112, .cx 370 113, .cx 372 114, .cx 374 115, .cx 376 116,
     .cx 378 117, .cx 380 118, .cx 382 119, .cx 384 120, .cx 386 121, .cx 388 122, .cx 390 123,
     .cx 392 124, .cx 394 125, .cx 396 126, .cx 398 127, .cx 400 128, .cx 402 129, .cx 404 130,
     .cx 406 131, .cx 408 132, .cx 410 133, .cx 412 134, .cx 414 135, .cx 416 136, .cx 418 137,
     .cx 420 138, .cx 422 139, .cx 424 140, .cx 426 141, .cx 428 142, .cx 430 143],
   [.cx 289 218, .cx 291 220, .cx 293 222, .cx 295 224, .cx 297 226, .cx 299 216, .cx 301 230,
     .cx 303 232, .cx 305 234, .cx 307 236, .cx 309 238, .cx 311 228, .cx 313 242, .cx 315 244,
     .cx 317 246, .cx 319 248, .cx 321 250, .cx 323 240, .cx 325 254, .cx 327 256, .cx 329 258,
     .cx 331 260, .cx 333 262, .cx 335 252, .cx 337 266, .cx 339 268, .cx 341 270, .cx 343 272,
     .cx 345 274, .cx 347 264, .cx 349 278, .cx 351 280, .cx 353 282, .cx 355 284, .cx 357 286,
     .cx 359 276, .cx 181 360, .cx 183 362, .cx 185 364, .cx 187 366, .cx 189 368, .cx 191 370,
     .cx 193 372, .cx 195 374, .cx 197 376, .cx 199 378, .cx 201 380, .cx 203 382, .cx 205 384,
     .cx 207 386, .cx 209 388, .cx 211 390, .cx 213 392, .cx 215 394, .cx 145 396, .cx 147 398,
     .cx 149 400, .cx 151 402, .cx 153 404, .cx 155 406, .cx 157 408, .cx 159 410, .cx 161 412,
     .cx 163 414, .cx 165 416, .cx 167 418, .cx 169 420, .cx 171 422, .cx 173 424, .cx 175 426,
     .cx 177 428, .cx 179 430],
   [.cx 72 289, .cx 73 291, .cx 74 293, .cx 75 295, .cx 76 297, .cx 77 299, .cx 78 301, .cx 79
     303, .cx 80 305, .cx 81 307, .cx 82 309, .cx 83 311, .cx 84 313, .cx 85 315, .cx 86 317,
     .cx 87 319, .cx 88 321, .cx 89 323, .cx 90 325, .cx 91 327, .cx 92 329, .cx 93 331, .cx 94
     333, .cx 95 335, .cx 96 337, .cx 97 339, .cx 98 341, .cx 99 343, .cx 100 345, .cx 101 347,
     .cx 102 349, .cx 103 351, .cx 104 353, .cx 105 355, .cx 106 357, .cx 107 359, .cx 18 181,
     .cx 19 183, .cx 20 185, .cx 21 187, .cx 22 189, .cx 23 191, .cx 24 193, .cx 25 195, .cx 26
     197, .cx 27 199, .cx 28 201, .cx 29 203, .cx 30 205, .cx 31 207, .cx 32 209, .cx 33 211,
     .cx 34 213, .cx 35 215, .cx 0 145, .cx 1 147, .cx 2 149, .cx 3 151, .cx 4 153, .cx 5 155,
     .cx 6 157, .cx 7 159, .cx 8 161, .cx 9 163, .cx 10 165, .cx 11 167, .cx 12 169, .cx 13 171,
     .cx 14 173, .cx 15 175, .cx 16 177, .cx 17 179],
   [.cx 72 289, .cx 73 291, .cx 74 293, .cx 75 295, .cx 76 297, .cx 77 299, .cx 78 301, .cx 79
     303, .cx 80 305, .cx 81 307, .cx 82 309, .cx 83 311, .cx 84 313, .cx 85 315, .cx 86 317,
     .cx 87 319, .cx 88 321, .cx 89 323, .cx 90 325, .cx 91 327, .cx 92 329, .cx 93 331, .cx 94
     333, .cx 95 335, .cx 96 337, .cx 97 339, .cx 98 341, .cx 99 343, .cx 100 345, .cx 101 347,
     .cx 102 349, .cx 103 351, .cx 104 353, .cx 105 355, .cx 106 357, .cx 107 359, .cx 5 155,
     .cx 0 145, .cx 1 147, .cx 2 149, .cx 3 151, .cx 4 153, .cx 11 167, .cx 6 157, .cx 7 159,
     .cx 8 161, .cx 9 163, .cx 10 165, .cx 17 179, .cx 12 169, .cx 13 171, .cx 14 173, .cx 15
     175, .cx 16 177, .cx 23 191, .cx 18 181, .cx 19 183, .cx 20 185, .cx 21 187, .cx 22 189,
     .cx 29 203, .cx 24 193, .cx 25 195, .cx 26 197, .cx 27 199, .cx 28 201, .cx 35 215, .cx 30
     205, .cx 31 207, .cx 32 209, .cx 33 211, .cx 34 213],
   [.cx 289 252, .cx 291 254, .cx 293 256, .cx 295 258, .cx 297 260, .cx 299 262, .cx 301 264,
     .cx 303 266, .cx 305 268, .cx 307 270, .cx 309 272, .cx 311 274, .cx 313 276, .cx 315 278,
     .cx 317 280, .cx 319 282, .cx 321 284, .cx 323 286, .cx 325 216, .cx 327 218, .cx 329 220,
     .cx 331 222, .cx 333 224, .cx 335 226, .cx 337 228, .cx 339 230, .cx 341 232, .cx 343 234,
     .cx 345 236, .cx 347 238, .cx 349 240, .cx 351 242, .cx 353 244, .cx 355 246, .cx 357 248,
     .cx 359 250, .cx 155 360, .cx 145 362, .cx 147 364, .cx 149 366, .cx 151 368, .cx 153 370,
     .cx 167 372, .cx 157 374, .cx 159 376, .cx 161 378, .cx 163 380, .cx 165 382, .cx 179 384,
     .cx 169 386, .cx 171 388, .cx 173 390, .cx 175 392, .cx 177 394, .cx 191 396, .cx 181 398,
     .cx 183 400, .cx 185 402, .cx 187 404, .cx 189 406, .cx 203 408, .cx 193 410, .cx 195 412,
     .cx 197 414, .cx 199 416, .cx 201 418, .cx 215 420, .cx 205 422, .cx 207 424, .cx 209 426,
     .cx 211 428, .cx 213 430],
   [.cx 252 54, .cx 254 55, .cx 256 56, .cx 258 57, .cx 260 58, .cx 262 59, .cx 264 60, .cx 266
     61, .cx 268 62, .cx 270 63, .cx 272 64, .cx 274 65, .cx 276 66, .cx 278 67, .cx 280 68, .cx
     282 69, .cx 284 70, .cx 286 71, .cx 216 36, .cx 218 37, .cx 220 38, .cx 222 39, .cx 224 40,
     .cx 226 41, .cx 228 42, .cx 230 43, .cx 232 44, .cx 234 45, .cx 236 46, .cx 238 47, .cx 240
     48, .cx 242 49, .cx 244 50, .cx 246 51, .cx 248 52, .cx 250 53, .cx 360 108, .cx 362 109,
     .cx 364 110, .cx 366 111, .cx 368 112, .cx 370 113, .cx 372 114, .cx 374 115, .cx 376 116,
     .cx 378 117, .cx 380 118, .cx 382 119, .cx 384 120, .cx 386 121, .cx 388 122, .cx 390 123,
     .cx 392 124, .cx 394 125, .cx 396 126, .cx 398 127, .cx 400 128, .cx 402 129, .cx 404 130,
     .cx 406 131, .cx 408 132, .cx 410 133, .cx 412 134, .cx 414 135, .cx 416 136, .cx 418 137,
     .cx 420 138, .cx 422 139, .cx 424 140, .cx 426 141, .cx 428 142, .cx 430 143],
   [.cx 289 252, .cx 291 254, .cx 293 256, .cx 295 258, .cx 297 260, .cx 299 262, .cx 301 264,
     .cx 303 266, .cx 305 268, .cx 307 270, .cx 309 272, .cx 311 274, .cx 313 276, .cx 315 278,
     .cx 317 280, .cx 319 282, .cx 321 284, .cx 323 286, .cx 325 216, .cx 327 218, .cx 329 220,
     .cx 331 222, .cx 333 224, .cx 335 226, .cx 337 228, .cx 339 230, .cx 341 232, .cx 343 234,
     .cx 345 236, .cx 347 238, .cx 349 240, .cx 351 242, .cx 353 244, .cx 355 246, .cx 357 248,
     .cx 359 250, .cx 155 360, .cx 145 362, .cx 147 364, .cx 149 366, .cx 151 368, .cx 153 370,
     .cx 167 372, .cx 157 374, .cx 159 376, .cx 161 378, .cx 163 380, .cx 165 382, .cx 179 384,
     .cx 169 386, .cx 171 388, .cx 173 390, .cx 175 392, .cx 177 394, .cx 191 396, .cx 181 398,
     .cx 183 400, .cx 185 402, .cx 187 404, .cx 189 406, .cx 203 408, .cx 193 410, .cx 195 412,
     .cx 197 414, .cx 199 416, .cx 201 418, .cx 215 420, .cx 205 422, .cx 207 424, .cx 209 426,
     .cx 211 428, .cx 213 430],
   [.cx 72 289, .cx 73 291, .cx 74 293, .cx 75 295, .cx 76 297, .cx 77 299, .cx 78 301, .cx 79
     303, .cx 80 305, .cx 81 307, .cx 82 309, .cx 83 311, .cx 84 313, .cx 85 315, .cx 86 317,
     .cx 87 319, .cx 88 321, .cx 89 323, .cx 90 325, .cx 91 327, .cx 92 329, .cx 93 331, .cx 94
     333, .cx 95 335, .cx 96 337, .cx 97 339, .cx 98 341, .cx 99 343, .cx 100 345, .cx 101 347,
     .cx 102 349, .cx 103 351, .cx 104 353, .cx 105 355, .cx 106 357, .cx 107 359, .cx 5 155,
     .cx 0 145, .cx 1 147, .cx 2 149, .cx 3 151, .cx 4 153, .cx 11 167, .cx 6 157, .cx 7 159,
     .cx 8 161, .cx 9 163, .cx 10 165, .cx 17 179, .cx 12 169, .cx 13 171, .cx 14 173, .cx 15
     175, .cx 16 177, .cx 23 191, .cx 18 181, .cx 19 183, .cx 20 185, .cx 21 187, .cx 22 189,
     .cx 29 203, .cx 24 193, .cx 25 195, .cx 26 197, .cx 27 199, .cx 28 201, .cx 35 215, .cx 30
     205, .cx 31 207, .cx 32 209, .cx 33 211, .cx 34 213],
   [.cx 72 289, .cx 73 291, .cx 74 293, .cx 75 295, .cx 76 297, .cx 77 299, .cx 78 301, .cx 79
     303, .cx 80 305, .cx 81 307, .cx 82 309, .cx 83 311, .cx 84 313, .cx 85 315, .cx 86 317,
     .cx 87 319, .cx 88 321, .cx 89 323, .cx 90 325, .cx 91 327, .cx 92 329, .cx 93 331, .cx 94
     333, .cx 95 335, .cx 96 337, .cx 97 339, .cx 98 341, .cx 99 343, .cx 100 345, .cx 101 347,
     .cx 102 349, .cx 103 351, .cx 104 353, .cx 105 355, .cx 106 357, .cx 107 359, .cx 4 153,
     .cx 5 155, .cx 0 145, .cx 1 147, .cx 2 149, .cx 3 151, .cx 10 165, .cx 11 167, .cx 6 157,
     .cx 7 159, .cx 8 161, .cx 9 163, .cx 16 177, .cx 17 179, .cx 12 169, .cx 13 171, .cx 14
     173, .cx 15 175, .cx 22 189, .cx 23 191, .cx 18 181, .cx 19 183, .cx 20 185, .cx 21 187,
     .cx 28 201, .cx 29 203, .cx 24 193, .cx 25 195, .cx 26 197, .cx 27 199, .cx 34 213, .cx 35
     215, .cx 30 205, .cx 31 207, .cx 32 209, .cx 33 211],
   [.cx 289 220, .cx 291 222, .cx 293 224, .cx 295 226, .cx 297 216, .cx 299 218, .cx 301 232,
     .cx 303 234, .cx 305 236, .cx 307 238, .cx 309 228, .cx 311 230, .cx 313 244, .cx 315 246,
     .cx 317 248, .cx 319 250, .cx 321 240, .cx 323 242, .cx 325 256, .cx 327 258, .cx 329 260,
     .cx 331 262, .cx 333 252, .cx 335 254, .cx 337 268, .cx 339 270, .cx 341 272, .cx 343 274,
     .cx 345 264, .cx 347 266, .cx 349 280, .cx 351 282, .cx 353 284, .cx 355 286, .cx 357 276,
     .cx 359 278, .cx 153 360, .cx 155 362, .cx 145 364, .cx 147 366, .cx 149 368, .cx 151 370,
     .cx 165 372, .cx 167 374, .cx 157 376, .cx 159 378, .cx 161 380, .cx 163 382, .cx 177 384,
     .cx 179 386, .cx 169 388, .cx 171 390, .cx 173 392, .cx 175 394, .cx 189 396, .cx 191 398,
     .cx 181 400, .cx 183 402, .cx 185 404, .cx 187 406, .cx 201 408, .cx 203 410, .cx 193 412,
     .cx 195 414, .cx 197 416, .cx 199 418, .cx 213 420, .cx 215 422, .cx 205 424, .cx 207 426,
     .cx 209 428, .cx 211 430],
   [.cx 220 38, .cx 222 39, .cx 224 40, .cx 226 41, .cx 216 36, .cx 218 37, .cx 232 44, .cx 234
     45, .cx 236 46, .cx 238 47, .cx 228 42, .cx 230 43, .cx 244 50, .cx 246 51, .cx 248 52, .cx
     250 53, .cx 240 48, .cx 242 49, .cx 256 56, .cx 258 57, .cx 260 58, .cx 262 59, .cx 252 54,
     .cx 254 55, .cx 268 62, .cx 270 63, .cx 272 64, .cx 274 65, .cx 264 60, .cx 266 61, .cx 280
     68, .cx 282 69, .cx 284 70, .cx 286 71, .cx 276 66, .cx 278 67, .cx 360 108, .cx 362 109,
     .cx 364 110, .cx 366 111, .cx 368 112, .cx 370 113, .cx 372 114, .cx 374 115, .cx 376 116,
     .cx 378 117, .cx 380 118, .cx 382 119, .cx 384 120, .cx 386 121, .cx 388 122, .cx 390 123,
     .cx 392 124, .cx 394 125, .cx 396 126, .cx 398 127, .cx 400 128, .cx 402 129, .cx 404 130,
     .cx 406 131, .cx 408 132, .cx 410 133, .cx 412 134, .cx 414 135, .cx 416 136, .cx 418 137,
     .cx 420 138, .cx 422 139, .cx 424 140, .cx 426 141, .cx 428 142, .cx 430 143],
   [.cx 289 220, .cx 291 222, .cx 293 224, .cx 295 226, .cx 297 216, .cx 299 218, .cx 301 232,
     .cx 303 234, .cx 305 236, .cx 307 238, .cx 309 228, .cx 311 230, .cx 313 244, .cx 315 246,
     .cx 317 248, .cx 319 250, .cx 321 240, .cx 323 242, .cx 325 256, .cx 327 258, .cx 329 260,
     .cx 331 262, .cx 333 252, .cx 335 254, .cx 337 268, .cx 339 270, .cx 341 272, .cx 343 274,
     .cx 345 264, .cx 347 266, .cx 349 280, .cx 351 282, .cx 353 284, .cx 355 286, .cx 357 276,
     .cx 359 278, .cx 153 360, .cx 155 362, .cx 145 364, .cx 147 366, .cx 149 368, .cx 151 370,
     .cx 165 372, .cx 167 374, .cx 157 376, .cx 159 378, .cx 161 380, .cx 163 382, .cx 177 384,
     .cx 179 386, .cx 169 388, .cx 171 390, .cx 173 392, .cx 175 394, .cx 189 396, .cx 191 398,
     .cx 181 400, .cx 183 402, .cx 185 404, .cx 187 406, .cx 201 408, .cx 203 410, .cx 193 412,
     .cx 195 414, .cx 197 416, .cx 199 418, .cx 213 420, .cx 215 422, .cx 205 424, .cx 207 426,
     .cx 209 428, .cx 211 430],
   [.cx 72 289, .cx 73 291, .cx 74 293, .cx 75 295, .cx 76 297, .cx 77 299, .cx 78 301, .cx 79
     303, .cx 80 305, .cx 81 307, .cx 82 309, .cx 83 311, .cx 84 313, .cx 85 315, .cx 86 317,
     .cx 87 319, .cx 88 321, .cx 89 323, .cx 90 325, .cx 91 327, .cx 92 329, .cx 93 331, .cx 94
     333, .cx 95 335, .cx 96 337, .cx 97 339, .cx 98 341, .cx 99 343, .cx 100 345, .cx 101 347,
     .cx 102 349, .cx 103 351, .cx 104 353, .cx 105 355, .cx 106 357, .cx 107 359, .cx 4 153,
     .cx 5 155, .cx 0 145, .cx 1 147, .cx 2 149, .cx 3 151, .cx 10 165, .cx 11 167, .cx 6 157,
     .cx 7 159, .cx 8 161, .cx 9 163, .cx 16 177, .cx 17 179, .cx 12 169, .cx 13 171, .cx 14
     173, .cx 15 175, .cx 22 189, .cx 23 191, .cx 18 181, .cx 19 183, .cx 20 185, .cx 21 187,
     .cx 28 201, .cx 29 203, .cx 24 193, .cx 25 195, .cx 26 197, .cx 27 199, .cx 34 213, .cx 35
     215, .cx 30 205, .cx 31 207, .cx 32 209, .cx 33 211],
   [.cx 72 288, .cx 73 290, .cx 74 292, .cx 75 294, .cx 76 296, .cx 77 298, .cx 78 300, .cx 79
     302, .cx 80 304, .cx 81 306, .cx 82 308, .cx 83 310, .cx 84 312, .cx 85 314, .cx 86 316,
     .cx 87 318, .cx 88 320, .cx 89 322, .cx 90 324, .cx 91 326, .cx 92 328, .cx 93 330, .cx 94
     332, .cx 95 334, .cx 96 336, .cx 97 338, .cx 98 340, .cx 99 342, .cx 100 344, .cx 101 346,
     .cx 102 348, .cx 103 350, .cx 104 352, .cx 105 354, .cx 106 356, .cx 107 358, .cx 66 277,
     .cx 67 279, .cx 68 281, .cx 69 283, .cx 70 285, .cx 71 287, .cx 36 217, .cx 37 219, .cx 38
     221, .cx 39 223, .cx 40 225, .cx 41 227, .cx 42 229, .cx 43 231, .cx 44 233, .cx 45 235,
     .cx 46 237, .cx 47 239, .cx 48 241, .cx 49 243, .cx 50 245, .cx 51 247, .cx 52 249, .cx 53
     251, .cx 54 253, .cx 55 255, .cx 56 257, .cx 57 259, .cx 58 261, .cx 59 263, .cx 60 265,
     .cx 61 267, .cx 62 269, .cx 63 271, .cx 64 273, .cx 65 275],
   [.cx 288 150, .cx 290 152, .cx 292 154, .cx 294 144, .cx 296 146, .cx 298 148, .cx 300 162,
     .cx 302 164, .cx 304 166, .cx 306 156, .cx 308 158, .cx 310 160, .cx 312 174, .cx 314 176,
     .cx 316 178, .cx 318 168, .cx 320 170, .cx 322 172, .cx 324 186, .cx 326 188, .cx 328 190,
     .cx 330 180, .cx 332 182, .cx 334 184, .cx 336 198, .cx 338 200, .cx 340 202, .cx 342 192,
     .cx 344 194, .cx 346 196, .cx 348 210, .cx 350 212, .cx 352 214, .cx 354 204, .cx 356 206,
     .cx 358 208, .cx 277 361, .cx 279 363, .cx 281 365, .cx 283 367, .cx 285 369, .cx 287 371,
     .cx 217 373, .cx 219 375, .cx 221 377, .cx 223 379, .cx 225 381, .cx 227 383, .cx 229 385,
     .cx 231 387, .cx 233 389, .cx 235 391, .cx 237 393, .cx 239 395, .cx 241 397, .cx 243 399,
     .cx 245 401, .cx 247 403, .cx 249 405, .cx 251 407, .cx 253 409, .cx 255 411, .cx 257 413,
     .cx 259 415, .cx 261 417, .cx 263 419, .cx 265 421, .cx 267 423, .cx 269 425, .cx 271 427,
     .cx 273 429, .cx 275 431],
   [.cx 150 3, .cx 152 4, .cx 154 5, .cx 144 0, .cx 146 1, .cx 148 2, .cx 162 9, .cx 164 10, .cx
     166 11, .cx 156 6, .cx 158 7, .cx 160 8, .cx 174 15, .cx 176 16, .cx 178 17, .cx 168 12,
     .cx 170 13, .cx 172 14, .cx 186 21, .cx 188 22, .cx 190 23, .cx 180 18, .cx 182 19, .cx 184
     20, .cx 198 27, .cx 200 28, .cx 202 29, .cx 192 24, .cx 194 25, .cx 196 26, .cx 210 33, .cx
     212 34, .cx 214 35, .cx 204 30, .cx 206 31, .cx 208 32, .cx 361 108, .cx 363 109, .cx 365
     110, .cx 367 111, .cx 369 112, .cx 371 113, .cx 373 114, .cx 375 115, .cx 377 116, .cx 379
     117, .cx 381 118, .cx 383 119, .cx 385 120, .cx 387 121, .cx 389 122, .cx 391 123, .cx 393
     124, .cx 395 125, .cx 397 126, .cx 399 127, .cx 401 128, .cx 403 129, .cx 405 130, .cx 407
     131, .cx 409 132, .cx 411 133, .cx 413 134, .cx 415 135, .cx 417 136, .cx 419 137, .cx 421
     138, .cx 423 139, .cx 425 140, .cx 427 141, .cx 429 142, .cx 431 143],
   [.cx 288 150, .cx 290 152, .cx 292 154, .cx 294 144, .cx 296 146, .cx 298 148, .cx 300 162,
     .cx 302 164, .cx 304 166, .cx 306 156, .cx 308 158, .cx 310 160, .cx 312 174, .cx 314 176,
     .cx 316 178, .cx 318 168, .cx 320 170, .cx 322 172, .cx 324 186, .cx 326 188, .cx 328 190,
     .cx 330 180, .cx 332 182, .cx 334 184, .cx 336 198, .cx 338 200, .cx 340 202, .cx 342 192,
     .cx 344 194, .cx 346 196, .cx 348 210, .cx 350 212, .cx 352 214, .cx 354 204, .cx 356 206,
     .cx 358 208, .cx 277 361, .cx 279 363, .cx 281 365, .cx 283 367, .cx 285 369, .cx 287 371,
     .cx 217 373, .cx 219 375, .cx 221 377, .cx 223 379, .cx 225 381, .cx 227 383, .cx 229 385,
     .cx 231 387, .cx 233 389, .cx 235 391, .cx 237 393, .cx 239 395, .cx 241 397, .cx 243 399,
     .cx 245 401, .cx 247 403, .cx 249 405, .cx 251 407, .cx 253 409, .cx 255 411, .cx 257 413,
     .cx 259 415, .cx 261 417, .cx 263 419, .cx 265 421, .cx 267 423, .cx 269 425, .cx 271 427,
     .cx 273 429, .cx 275 431],
   [.cx 72 288, .cx 73 290, .cx 74 292, .cx 75 294, .cx 76 296, .cx 77 298, .cx 78 300, .cx 79
     302, .cx 80 304, .cx 81 306, .cx 82 308, .cx 83 310, .cx 84 312, .cx 85 314, .cx 86 316,
     .cx 87 318, .cx 88 320, .cx 89 322, .cx 90 324, .cx 91 326, .cx 92 328, .cx 93 330, .cx 94
     332, .cx 95 334, .cx 96 336, .cx 97 338, .cx 98 340, .cx 99 342, .cx 100 344, .cx 101 346,
     .cx 102 348, .cx 103 350, .cx 104 352, .cx 105 354, .cx 106 356, .cx 107 358, .cx 66 277,
     .cx 67 279, .cx 68 281, .cx 69 283, .cx 70 285, .cx 71 287, .cx 36 217, .cx 37 219, .cx 38
     221, .cx 39 223, .cx 40 225, .cx 41 227, .cx 42 229, .cx 43 231, .cx 44 233, .cx 45 235,
     .cx 46 237, .cx 47 239, .cx 48 241, .cx 49 243, .cx 50 245, .cx 51 247, .cx 52 249, .cx 53
     251, .cx 54 253, .cx 55 255, .cx 56 257, .cx 57 259, .cx 58 261, .cx 59 263, .cx 60 265,
     .cx 61 267, .cx 62 269, .cx 63 271, .cx 64 273, .cx 65 275],
   [.cx 72 288, .cx 73 290, .cx 74 292, .cx 75 294, .cx 76 296, .cx 77 298, .cx 78 300, .cx 79
     302, .cx 80 304, .cx 81 306, .cx 82 308, .cx 83 310, .cx 84 312, .cx 85 314, .cx 86 316,
     .cx 87 318, .cx 88 320, .cx 89 322, .cx 90 324, .cx 91 326, .cx 92 328, .cx 93 330, .cx 94
     332, .cx 95 334, .cx 96 336, .cx 97 338, .cx 98 340, .cx 99 342, .cx 100 344, .cx 101 346,
     .cx 102 348, .cx 103 350, .cx 104 352, .cx 105 354, .cx 106 356, .cx 107 358],
   [.cx 288 168, .cx 290 170, .cx 292 172, .cx 294 174, .cx 296 176, .cx 298 178, .cx 300 180,
     .cx 302 182, .cx 304 184, .cx 306 186, .cx 308 188, .cx 310 190, .cx 312 192, .cx 314 194,
     .cx 316 196, .cx 318 198, .cx 320 200, .cx 322 202, .cx 324 204, .cx 326 206, .cx 328 208,
     .cx 330 210, .cx 332 212, .cx 334 214, .cx 336 144, .cx 338 146, .cx 340 148, .cx 342 150,
     .cx 344 152, .cx 346 154, .cx 348 156, .cx 350 158, .cx 352 160, .cx 354 162, .cx 356 164,
     .cx 358 166],
   [.cx 168 12, .cx 170 13, .cx 172 14, .cx 174 15, .cx 176 16, .cx 178 17, .cx 180 18, .cx 182
     19, .cx 184 20, .cx 186 21, .cx 188 22, .cx 190 23, .cx 192 24, .cx 194 25, .cx 196 26, .cx
     198 27, .cx 200 28, .cx 202 29, .cx 204 30, .cx 206 31, .cx 208 32, .cx 210 33, .cx 212 34,
     .cx 214 35, .cx 144 0, .cx 146 1, .cx 148 2, .cx 150 3, .cx 152 4, .cx 154 5, .cx 156 6,
     .cx 158 7, .cx 160 8, .cx 162 9, .cx 164 10, .cx 166 11],
   [.cx 288 168, .cx 290 170, .cx 292 172, .cx 294 174, .cx 296 176, .cx 298 178, .cx 300 180,
     .cx 302 182, .cx 304 184, .cx 306 186, .cx 308 188, .cx 310 190, .cx 312 192, .cx 314 194,
     .cx 316 196, .cx 318 198, .cx 320 200, .cx 322 202, .cx 324 204, .cx 326 206, .cx 328 208,
     .cx 330 210, .cx 332 212, .cx 334 214, .cx 336 144, .cx 338 146, .cx 340 148, .cx 342 150,
     .cx 344 152, .cx 346 154, .cx 348 156, .cx 350 158, .cx 352 160, .cx 354 162, .cx 356 164,
     .cx 358 166],
   [.cx 72 288, .cx 73 290, .cx 74 292, .cx 75 294, .cx 76 296, .cx 77 298, .cx 78 300, .cx 79
     302, .cx 80 304, .cx 81 306, .cx 82 308, .cx 83 310, .cx 84 312, .cx 85 314, .cx 86 316,
     .cx 87 318, .cx 88 320, .cx 89 322, .cx 90 324, .cx 91 326, .cx 92 328, .cx 93 330, .cx 94
     332, .cx 95 334, .cx 96 336, .cx 97 338, .cx 98 340, .cx 99 342, .cx 100 344, .cx 101 346,
     .cx 102 348, .cx 103 350, .cx 104 352, .cx 105 354, .cx 106 356, .cx 107 358],
   [.m1 true 72 0, .m1 true 73 1, .m1 true 74 2, .m1 true 75 3, .m1 true 76 4, .m1 true 77 5,
     .m1 true 78 6, .m1 true 79 7, .m1 true 80 8, .m1 true 81 9, .m1 true 82 10, .m1 true 83 11,
     .m1 true 84 12, .m1 true 85 13, .m1 true 86 14, .m1 true 87 15, .m1 true 88 16, .m1 true 89
     17, .m1 true 90 18, .m1 true 91 19, .m1 true 92 20, .m1 true 93 21, .m1 true 94 22, .m1
     true 95 23, .m1 true 96 24, .m1 true 97 25, .m1 true 98 26, .m1 true 99 27, .m1 true 100
     28, .m1 true 101 29, .m1 true 102 30, .m1 true 103 31, .m1 true 104 32, .m1 true 105 33,
     .m1 true 106 34, .m1 true 107 35, .m1 false 108 36, .m1 false 109 37, .m1 false 110 38, .m1
     false 111 39, .m1 false 112 40, .m1 false 113 41, .m1 false 114 42, .m1 false 115 43, .m1
     false 116 44, .m1 false 117 45, .m1 false 118 46, .m1 false 119 47, .m1 false 120 48, .m1
     false 121 49, .m1 false 122 50, .m1 false 123 51, .m1 false 124 52, .m1 false 125 53, .m1
     false 126 54, .m1 false 127 55, .m1 false 128 56, .m1 false 129 57, .m1 false 130 58, .m1
     false 131 59, .m1 false 132 60, .m1 false 133 61, .m1 false 134 62, .m1 false 135 63, .m1
     false 136 64, .m1 false 137 65, .m1 false 138 66, .m1 false 139 67, .m1 false 140 68, .m1
     false 141 69, .m1 false 142 70, .m1 false 143 71]]

/-- The regions of the lower bound with their weights. -/
def regions : List (ℕ × ℕ) :=
  [(0x7f, 1)]

/-- The potentials of the sites, `1` bits for each site. -/
def potentials : ℕ :=
  0x7f

/-- The ancilla site of a vertex that takes a neighbor. -/
def side : BD 6 6 ⊕ Fin (6 * 6 + 6 * 6) → BD 6 6 ⊕ Fin (6 * 6 + 6 * 6) → Bool
  | Sum.inl _, Sum.inr j => bbKind 6 6 j
  | Sum.inr _, Sum.inl (Sum.inr _) => true
  | _, _ => false

/-- The same in terms of the numbers of the vertices. -/
def sideN (u v : ℕ) : Bool := cond (Nat.ble (Nat.succ u) 72) (Nat.ble 108 v) (Nat.ble 36 v)

/-- The Tanner graph with two ancilla sites for every vertex. -/
def graph (σ : Fin (6 * 6 + 6 * 6) → ZMod 2) :
    SimpleGraph ((BD 6 6 ⊕ Fin (6 * 6 + 6 * 6)) ⊕ (BD 6 6 ⊕ Fin (6 * 6 + 6 * 6)) × Bool) :=
  splitGraph (tanner (bbCode 6 6 polyA polyB σ)) side

/-- The placement of the data qubits. -/
def place (σ : Fin (6 * 6 + 6 * 6) → ZMod 2) :
    BD 6 6 ↪ (BD 6 6 ⊕ Fin (6 * 6 + 6 * 6)) ⊕ (BD 6 6 ⊕ Fin (6 * 6 + 6 * 6)) × Bool :=
  splitPos (tannerPos (bbCode 6 6 polyA polyB σ))

/-- The neighbors of every site. -/
def neighbors : List (List ℕ) :=
  [[144, 145], [146, 147], [148, 149], [150, 151], [152, 153], [154, 155],
    [156, 157], [158, 159], [160, 161], [162, 163], [164, 165], [166, 167],
    [168, 169], [170, 171], [172, 173], [174, 175], [176, 177], [178, 179],
    [180, 181], [182, 183], [184, 185], [186, 187], [188, 189], [190, 191],
    [192, 193], [194, 195], [196, 197], [198, 199], [200, 201], [202, 203],
    [204, 205], [206, 207], [208, 209], [210, 211], [212, 213], [214, 215],
    [216, 217], [218, 219], [220, 221], [222, 223], [224, 225], [226, 227],
    [228, 229], [230, 231], [232, 233], [234, 235], [236, 237], [238, 239],
    [240, 241], [242, 243], [244, 245], [246, 247], [248, 249], [250, 251],
    [252, 253], [254, 255], [256, 257], [258, 259], [260, 261], [262, 263],
    [264, 265], [266, 267], [268, 269], [270, 271], [272, 273], [274, 275],
    [276, 277], [278, 279], [280, 281], [282, 283], [284, 285], [286, 287],
    [288, 289], [290, 291], [292, 293], [294, 295], [296, 297], [298, 299],
    [300, 301], [302, 303], [304, 305], [306, 307], [308, 309], [310, 311],
    [312, 313], [314, 315], [316, 317], [318, 319], [320, 321], [322, 323],
    [324, 325], [326, 327], [328, 329], [330, 331], [332, 333], [334, 335],
    [336, 337], [338, 339], [340, 341], [342, 343], [344, 345], [346, 347],
    [348, 349], [350, 351], [352, 353], [354, 355], [356, 357], [358, 359],
    [360, 361], [362, 363], [364, 365], [366, 367], [368, 369], [370, 371],
    [372, 373], [374, 375], [376, 377], [378, 379], [380, 381], [382, 383],
    [384, 385], [386, 387], [388, 389], [390, 391], [392, 393], [394, 395],
    [396, 397], [398, 399], [400, 401], [402, 403], [404, 405], [406, 407],
    [408, 409], [410, 411], [412, 413], [414, 415], [416, 417], [418, 419],
    [420, 421], [422, 423], [424, 425], [426, 427], [428, 429], [430, 431],
    [0, 294, 336, 348], [0, 362, 364, 396], [1, 296, 338, 350], [1, 364, 366, 398], [2, 298, 340, 352], [2, 366, 368, 400],
    [3, 288, 342, 354], [3, 368, 370, 402], [4, 290, 344, 356], [4, 360, 370, 404], [5, 292, 346, 358], [5, 360, 362, 406],
    [6, 288, 306, 348], [6, 374, 376, 408], [7, 290, 308, 350], [7, 376, 378, 410], [8, 292, 310, 352], [8, 378, 380, 412],
    [9, 294, 300, 354], [9, 380, 382, 414], [10, 296, 302, 356], [10, 372, 382, 416], [11, 298, 304, 358], [11, 372, 374, 418],
    [12, 288, 300, 318], [12, 386, 388, 420], [13, 290, 302, 320], [13, 388, 390, 422], [14, 292, 304, 322], [14, 390, 392, 424],
    [15, 294, 306, 312], [15, 392, 394, 426], [16, 296, 308, 314], [16, 384, 394, 428], [17, 298, 310, 316], [17, 384, 386, 430],
    [18, 300, 312, 330], [18, 360, 398, 400], [19, 302, 314, 332], [19, 362, 400, 402], [20, 304, 316, 334], [20, 364, 402, 404],
    [21, 306, 318, 324], [21, 366, 404, 406], [22, 308, 320, 326], [22, 368, 396, 406], [23, 310, 322, 328], [23, 370, 396, 398],
    [24, 312, 324, 342], [24, 372, 410, 412], [25, 314, 326, 344], [25, 374, 412, 414], [26, 316, 328, 346], [26, 376, 414, 416],
    [27, 318, 330, 336], [27, 378, 416, 418], [28, 320, 332, 338], [28, 380, 408, 418], [29, 322, 334, 340], [29, 382, 408, 410],
    [30, 324, 336, 354], [30, 384, 422, 424], [31, 326, 338, 356], [31, 386, 424, 426], [32, 328, 340, 358], [32, 388, 426, 428],
    [33, 330, 342, 348], [33, 390, 428, 430], [34, 332, 344, 350], [34, 392, 420, 430], [35, 334, 346, 352], [35, 394, 420, 422],
    [36, 297, 299, 325], [36, 367, 373, 385], [37, 289, 299, 327], [37, 369, 375, 387], [38, 289, 291, 329], [38, 371, 377, 389],
    [39, 291, 293, 331], [39, 361, 379, 391], [40, 293, 295, 333], [40, 363, 381, 393], [41, 295, 297, 335], [41, 365, 383, 395],
    [42, 309, 311, 337], [42, 379, 385, 397], [43, 301, 311, 339], [43, 381, 387, 399], [44, 301, 303, 341], [44, 383, 389, 401],
    [45, 303, 305, 343], [45, 373, 391, 403], [46, 305, 307, 345], [46, 375, 393, 405], [47, 307, 309, 347], [47, 377, 395, 407],
    [48, 321, 323, 349], [48, 391, 397, 409], [49, 313, 323, 351], [49, 393, 399, 411], [50, 313, 315, 353], [50, 395, 401, 413],
    [51, 315, 317, 355], [51, 385, 403, 415], [52, 317, 319, 357], [52, 387, 405, 417], [53, 319, 321, 359], [53, 389, 407, 419],
    [54, 289, 333, 335], [54, 403, 409, 421], [55, 291, 325, 335], [55, 405, 411, 423], [56, 293, 325, 327], [56, 407, 413, 425],
    [57, 295, 327, 329], [57, 397, 415, 427], [58, 297, 329, 331], [58, 399, 417, 429], [59, 299, 331, 333], [59, 401, 419, 431],
    [60, 301, 345, 347], [60, 361, 415, 421], [61, 303, 337, 347], [61, 363, 417, 423], [62, 305, 337, 339], [62, 365, 419, 425],
    [63, 307, 339, 341], [63, 367, 409, 427], [64, 309, 341, 343], [64, 369, 411, 429], [65, 311, 343, 345], [65, 371, 413, 431],
    [66, 313, 357, 359], [66, 361, 373, 427], [67, 315, 349, 359], [67, 363, 375, 429], [68, 317, 349, 351], [68, 365, 377, 431],
    [69, 319, 351, 353], [69, 367, 379, 421], [70, 321, 353, 355], [70, 369, 381, 423], [71, 323, 355, 357], [71, 371, 383, 425],
    [72, 150, 156, 168], [72, 218, 220, 252], [73, 152, 158, 170], [73, 220, 222, 254], [74, 154, 160, 172], [74, 222, 224, 256],
    [75, 144, 162, 174], [75, 224, 226, 258], [76, 146, 164, 176], [76, 216, 226, 260], [77, 148, 166, 178], [77, 216, 218, 262],
    [78, 162, 168, 180], [78, 230, 232, 264], [79, 164, 170, 182], [79, 232, 234, 266], [80, 166, 172, 184], [80, 234, 236, 268],
    [81, 156, 174, 186], [81, 236, 238, 270], [82, 158, 176, 188], [82, 228, 238, 272], [83, 160, 178, 190], [83, 228, 230, 274],
    [84, 174, 180, 192], [84, 242, 244, 276], [85, 176, 182, 194], [85, 244, 246, 278], [86, 178, 184, 196], [86, 246, 248, 280],
    [87, 168, 186, 198], [87, 248, 250, 282], [88, 170, 188, 200], [88, 240, 250, 284], [89, 172, 190, 202], [89, 240, 242, 286],
    [90, 186, 192, 204], [90, 216, 254, 256], [91, 188, 194, 206], [91, 218, 256, 258], [92, 190, 196, 208], [92, 220, 258, 260],
    [93, 180, 198, 210], [93, 222, 260, 262], [94, 182, 200, 212], [94, 224, 252, 262], [95, 184, 202, 214], [95, 226, 252, 254],
    [96, 144, 198, 204], [96, 228, 266, 268], [97, 146, 200, 206], [97, 230, 268, 270], [98, 148, 202, 208], [98, 232, 270, 272],
    [99, 150, 192, 210], [99, 234, 272, 274], [100, 152, 194, 212], [100, 236, 264, 274], [101, 154, 196, 214], [101, 238, 264, 266],
    [102, 144, 156, 210], [102, 240, 278, 280], [103, 146, 158, 212], [103, 242, 280, 282], [104, 148, 160, 214], [104, 244, 282, 284],
    [105, 150, 162, 204], [105, 246, 284, 286], [106, 152, 164, 206], [106, 248, 276, 286], [107, 154, 166, 208], [107, 250, 276, 278],
    [108, 153, 155, 181], [108, 223, 265, 277], [109, 145, 155, 183], [109, 225, 267, 279], [110, 145, 147, 185], [110, 227, 269, 281],
    [111, 147, 149, 187], [111, 217, 271, 283], [112, 149, 151, 189], [112, 219, 273, 285], [113, 151, 153, 191], [113, 221, 275, 287],
    [114, 165, 167, 193], [114, 217, 235, 277], [115, 157, 167, 195], [115, 219, 237, 279], [116, 157, 159, 197], [116, 221, 239, 281],
    [117, 159, 161, 199], [117, 223, 229, 283], [118, 161, 163, 201], [118, 225, 231, 285], [119, 163, 165, 203], [119, 227, 233, 287],
    [120, 177, 179, 205], [120, 217, 229, 247], [121, 169, 179, 207], [121, 219, 231, 249], [122, 169, 171, 209], [122, 221, 233, 251],
    [123, 171, 173, 211], [123, 223, 235, 241], [124, 173, 175, 213], [124, 225, 237, 243], [125, 175, 177, 215], [125, 227, 239, 245],
    [126, 145, 189, 191], [126, 229, 241, 259], [127, 147, 181, 191], [127, 231, 243, 261], [128, 149, 181, 183], [128, 233, 245, 263],
    [129, 151, 183, 185], [129, 235, 247, 253], [130, 153, 185, 187], [130, 237, 249, 255], [131, 155, 187, 189], [131, 239, 251, 257],
    [132, 157, 201, 203], [132, 241, 253, 271], [133, 159, 193, 203], [133, 243, 255, 273], [134, 161, 193, 195], [134, 245, 257, 275],
    [135, 163, 195, 197], [135, 247, 259, 265], [136, 165, 197, 199], [136, 249, 261, 267], [137, 167, 199, 201], [137, 251, 263, 269],
    [138, 169, 213, 215], [138, 253, 265, 283], [139, 171, 205, 215], [139, 255, 267, 285], [140, 173, 205, 207], [140, 257, 269, 287],
    [141, 175, 207, 209], [141, 259, 271, 277], [142, 177, 209, 211], [142, 261, 273, 279], [143, 179, 211, 213], [143, 263, 275, 281]]

lemma side_block : ∀ j : Fin (6 * 6 + 6 * 6), Nat.ble 108 (72 + j) = bbKind 6 6 j := by decide +kernel

lemma side_check : ∀ q : BD 6 6, Nat.ble 36 ((bbCoding 6 6).enc q) = q.isRight := by decide +kernel

lemma side_eq (q : BD 6 6) (j : Fin (6 * 6 + 6 * 6)) :
    sideN ((bbCoding 6 6).enc q) (72 + j) = side (Sum.inl q) (Sum.inr j) ∧
      sideN (72 + j) ((bbCoding 6 6).enc q) = side (Sum.inr j) (Sum.inl q) := by
  constructor
  · unfold sideN
    rw [show Nat.ble (Nat.succ ((bbCoding 6 6).enc q)) 72 = true from
      ble_succ.mpr ((bbCoding 6 6).enc_lt q), cond_true, side_block]
    rfl
  · have h : Nat.ble (Nat.succ (72 + (j : ℕ))) 72 = false := by
      rw [Bool.eq_false_iff]
      exact fun h => absurd (ble_succ.mp h) (by omega)
    unfold sideN
    rw [h, cond_false, side_check]
    rcases q with q | q <;> rfl

lemma run : splitRun 72 72 42 sideN Bb72.hx Bb72.hz Bb72.gx Bb72.gz prog = true := by decide +kernel

lemma low : splitLow 72 72 60 1 potentials 1 sideN Bb72.hx Bb72.hz regions = true := by
  decide +kernel

lemma counts : (prog.countP fun l => l.any Gate.isCx) = 35 ∧
    (prog.countP fun l => l.any Gate.isTwo) = 35 ∧ prog.length = 37 := by decide +kernel

/-- **The code `[[72,12]]` on the Tanner graph with two more ancilla qubits for every vertex.** -/
theorem row (σ : Fin (6 * 6 + 6 * 6) → ZMod 2) :
    TableRow (graph σ) (place σ) (bbCode 6 6 polyA polyB σ) 72 12 432 2 2 35 35 37 := by
  have h := split_row (n := 72) (r := 6 * 6 + 6 * 6) (bbCoding 6 6) (bbKind 6 6) (bbRow 6 6 polyA polyB)
    Bb72.hx Bb72.hz Bb72.gx Bb72.gz rfl (by decide +kernel) Bb72.checks.1 Bb72.checks.2
    (by decide +kernel) Bb72.ranks side sideN side_eq run low σ
  rw [counts.1, counts.2.1, counts.2.2] at h
  exact h

lemma lists : (∀ l ∈ neighbors, l.length ≤ 4) ∧ splitAll 144
    (fun f => tannerAll 72 f Bb72.hx Bb72.hz 72) sideN
    (fun i j => cond (memB j (nth neighbors i)) (memB i (nth neighbors j)) false) = true := by
  decide +kernel

/-- **Every site has at most four neighbors.** -/
theorem degree (σ : Fin (6 * 6 + 6 * 6) → ZMod 2)
    (v : (BD 6 6 ⊕ Fin (6 * 6 + 6 * 6)) ⊕ (BD 6 6 ⊕ Fin (6 * 6 + 6 * 6)) × Bool) :
    ((graph σ).neighborSet v).ncard ≤ 4 := by
  obtain ⟨hlz, hX, hZ⟩ := rows_of_formula (bbCoding 6 6).enc (bbKind 6 6) (bbRow 6 6 polyA polyB)
    Bb72.hx Bb72.hz rfl (by decide +kernel) Bb72.checks.1 Bb72.checks.2
  exact degree_of_lists (graph σ) (splitCoding (sumCoding (6 * 6 + 6 * 6) (bbCoding 6 6)))
    (splitAll 144 (fun f => tannerAll 72 f Bb72.hx Bb72.hz 72) sideN)
    (splitAll_sound (sumCoding _ (bbCoding 6 6)) (tannerAll_edges (bbCoding 6 6) _ _ σ Bb72.hx Bb72.hz
      rfl hlz hX hZ) (side_agree (bbCoding 6 6) _ _ σ side sideN side_eq)) neighbors lists.1 lists.2 v

end C3.Split72
