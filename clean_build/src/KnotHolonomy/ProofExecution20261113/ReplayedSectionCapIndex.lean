import ProofSource
import KnotHolonomy.ProofExecution20261113.ReplayedSectionCapChart
import KnotHolonomy.ProofExecution20261113.OriginalTheHighReferenceSuppliesTheLowOrbitIndexThreshold

noncomputable section
set_option Elab.async false
set_option debug.skipKernelTC false
set_option autoImplicit false
set_option maxRecDepth 164000
set_option maxHeartbeats 1200000000

-- Recovered declarations. Each block is checked from its terms by Lean.

check_proof_terms 4 r###"
-- "KnotHolonomy.ContractRevision20261109.SourceCapLocalTransitionIndex.nativeDiskDeckPowerMap._proof_1"
name 1 str 0 "KnotHolonomy"
name 2 str 1 "ContractRevision20261109"
name 3 str 2 "SourceCapLocalTransitionIndex"
name 4 str 3 "nativeDiskDeckPowerMap"
name 5 str 4 "_proof_1"
name 6 str 0 "RingHomInvPair"
term 1 const 6 0 0
name 7 str 0 "Real"
term 2 const 7
term 3 app 1 2
term 4 app 3 2
name 8 str 0 "CommSemiring"
name 9 str 8 "toSemiring"
term 5 const 9 0
term 6 app 5 2
name 10 str 0 "Semifield"
name 11 str 10 "toCommSemiring"
term 7 const 11 0
term 8 app 7 2
name 12 str 0 "Field"
name 13 str 12 "toSemifield"
term 9 const 13 0
term 10 app 9 2
name 14 str 0 "NormedField"
name 15 str 14 "toField"
term 11 const 15 0
term 12 app 11 2
name 16 str 0 "DenselyNormedField"
name 17 str 16 "toNormedField"
term 13 const 17 0
term 14 app 13 2
name 18 str 0 "RCLike"
name 19 str 18 "toDenselyNormedField"
term 15 const 19 0
term 16 app 15 2
name 20 str 7 "instRCLike"
term 17 const 20
term 18 app 16 17
term 19 app 14 18
term 20 app 12 19
term 21 app 10 20
term 22 app 8 21
term 23 app 6 22
term 24 app 4 23
term 25 app 24 23
name 21 str 0 "RingHom"
name 22 str 21 "id"
term 26 const 22 0
term 27 app 26 2
name 23 str 0 "Semiring"
name 24 str 23 "toNonAssocSemiring"
term 28 const 24 0
term 29 app 28 2
term 30 app 29 23
term 31 app 27 30
term 32 app 25 31
term 33 app 32 31
name 25 str 6 "ids"
term 34 const 25 0
term 35 app 34 2
term 36 app 35 23
theorem 5 : 33 := 36 universes family 5
-- "KnotHolonomy.ContractRevision20261109.SourceCapLocalTransitionIndex.nativeDiskDeckPowerMap._proof_2"
name 26 str 4 "_proof_2"
name 27 str 0 "n"
name 28 str 0 "Nat"
term 37 const 28
name 29 str 0 "i"
name 30 str 0 "Fin"
term 38 const 30
term 39 bvar 0
term 40 app 38 39
name 31 str 0 "r"
name 32 str 0 "Continuous"
term 41 const 32 0 0
name 33 str 0 "Subtype"
level 1 succ 0
term 42 const 33 1
name 34 str 0 "EuclideanSpace"
term 43 const 34 0 0
term 44 app 43 2
name 35 str 0 "OfNat"
name 36 str 35 "ofNat"
term 45 const 36 0
term 46 app 45 37
term 47 nat 2
term 48 app 46 47
name 37 str 0 "instOfNatNat"
term 49 const 37
term 50 app 49 47
term 51 app 48 50
term 52 app 38 51
term 53 app 44 52
term 54 app 42 53
name 38 str 0 "x"
name 39 str 1 "Dots"
name 40 str 39 "SharedGeometry"
name 41 str 40 "E2"
term 55 const 41
name 42 str 0 "Membership"
name 43 str 42 "mem"
term 56 const 43 0 0
term 57 app 56 55
name 44 str 0 "Set"
term 58 const 44 0
term 59 app 58 55
term 60 app 57 59
name 45 str 44 "instMembership"
term 61 const 45 0
term 62 app 61 55
term 63 app 60 62
name 46 str 2 "SourceNativeProductAngleCover"
name 47 str 46 "puncturedNativeDisk"
term 64 const 47
term 65 bvar 1
term 66 app 64 65
term 67 app 63 66
term 68 app 67 39
term 69 lambda explicit 38 55 68
term 70 app 54 69
term 71 app 41 70
term 72 app 71 70
name 48 str 0 "instTopologicalSpaceSubtype"
term 73 const 48 0
term 74 app 73 53
term 75 app 74 69
name 49 str 0 "UniformSpace"
name 50 str 49 "toTopologicalSpace"
term 76 const 50 0
term 77 app 76 53
name 51 str 0 "PseudoMetricSpace"
name 52 str 51 "toUniformSpace"
term 78 const 52 0
term 79 app 78 53
name 53 str 0 "SeminormedAddCommGroup"
name 54 str 53 "toPseudoMetricSpace"
term 80 const 54 0
term 81 app 80 53
name 55 str 0 "PiLp"
name 56 str 55 "seminormedAddCommGroup"
term 82 const 56 0 0
name 57 str 0 "ENNReal"
term 83 const 57
term 84 app 45 83
term 85 app 84 47
name 58 str 0 "instOfNatAtLeastTwo"
term 86 const 58 0
term 87 app 86 83
term 88 app 87 47
name 59 str 0 "AddMonoidWithOne"
name 60 str 59 "toNatCast"
term 89 const 60 0
term 90 app 89 83
name 61 str 0 "AddCommMonoidWithOne"
name 62 str 61 "toAddMonoidWithOne"
term 91 const 62 0
term 92 app 91 83
name 63 str 57 "instAddCommMonoidWithOne"
term 93 const 63
term 94 app 92 93
term 95 app 90 94
term 96 app 88 95
name 64 str 55 "innerProductSpace"
name 65 str 64 "_proof_1"
term 97 const 65
term 98 app 96 97
term 99 app 85 98
term 100 app 82 99
term 101 app 100 52
name 66 str 38 "_@"
name 67 str 66 "Mathlib"
name 68 str 67 "Analysis"
name 69 str 68 "InnerProductSpace"
name 70 str 69 "PiL2"
name 71 num 70 209079104
name 72 str 71 "_hygCtx"
name 73 str 72 "_hyg"
name 74 num 73 45
term 102 lambda explicit 74 52 2
term 103 app 101 102
name 75 str 0 "fact_one_le_two_ennreal"
term 104 const 75
term 105 app 103 104
name 76 str 30 "fintype"
term 106 const 76
term 107 app 106 51
term 108 app 105 107
name 77 str 0 "NonUnitalSeminormedRing"
name 78 str 77 "toSeminormedAddCommGroup"
term 109 const 78 0
term 110 app 109 2
name 79 str 0 "NonUnitalSeminormedCommRing"
name 80 str 79 "toNonUnitalSeminormedRing"
term 111 const 80 0
term 112 app 111 2
name 81 str 0 "SeminormedCommRing"
name 82 str 81 "toNonUnitalSeminormedCommRing"
term 113 const 82 0
term 114 app 113 2
name 83 str 0 "NormedCommRing"
name 84 str 83 "toSeminormedCommRing"
term 115 const 84 0
term 116 app 115 2
name 85 str 14 "toNormedCommRing"
term 117 const 85 0
term 118 app 117 2
term 119 app 118 19
term 120 app 116 119
term 121 app 114 120
term 122 app 112 121
term 123 app 110 122
term 124 lambda explicit 29 52 123
term 125 app 108 124
term 126 app 81 125
term 127 app 79 126
term 128 app 77 127
term 129 app 75 128
term 130 app 72 129
term 131 app 130 129
name 86 str 33 "mk"
term 132 const 86 1
term 133 app 132 53
term 134 bvar 2
term 135 app 64 134
term 136 app 63 135
term 137 app 136 39
term 138 lambda explicit 38 55 137
term 139 app 133 138
name 87 str 0 "Function"
name 88 str 87 "comp"
term 140 const 88 1 1 1
term 141 app 54 138
term 142 app 140 141
name 89 str 0 "Complex"
term 143 const 89
term 144 app 142 143
term 145 app 144 53
name 90 str 0 "DFunLike"
name 91 str 90 "coe"
term 146 const 91 1 1 1
name 92 str 0 "LinearIsometryEquiv"
term 147 const 92 0 0 0 0
term 148 app 147 2
term 149 app 148 2
term 150 app 149 23
term 151 app 150 23
term 152 app 151 31
term 153 app 152 31
term 154 const 5
term 155 app 153 154
term 156 app 155 154
term 157 app 156 143
term 158 app 157 53
name 93 str 0 "NormedAddCommGroup"
name 94 str 93 "toSeminormedAddCommGroup"
term 159 const 94 0
term 160 app 159 143
name 95 str 89 "instNormedAddCommGroup"
term 161 const 95
term 162 app 160 161
term 163 app 158 162
term 164 app 163 125
name 96 str 0 "NormedSpace"
name 97 str 96 "toModule"
term 165 const 97 0 0
term 166 app 165 2
term 167 app 166 143
term 168 app 167 19
term 169 app 168 162
name 98 str 0 "InnerProductSpace"
name 99 str 98 "toNormedSpace"
term 170 const 99 0 0
term 171 app 170 2
term 172 app 171 143
term 173 app 172 17
term 174 app 173 162
name 100 str 0 "instInnerProductSpaceRealComplex"
term 175 const 100
term 176 app 174 175
term 177 app 169 176
term 178 app 164 177
name 101 str 0 "WithLp"
name 102 str 101 "instModule"
term 179 const 102 0 0
term 180 app 179 99
term 181 app 180 2
term 182 forall explicit 29 52 2
term 183 app 181 182
term 184 app 183 23
name 103 str 0 "Pi"
name 104 str 103 "addCommGroup"
term 185 const 104 0 0
term 186 app 185 52
term 187 app 186 102
name 105 str 53 "toAddCommGroup"
term 188 const 105 0
term 189 app 188 2
term 190 app 189 123
term 191 lambda explicit 29 52 190
term 192 app 187 191
term 193 app 184 192
name 106 str 103 "Function"
name 107 str 106 "module"
term 194 const 107 0 0 0
term 195 app 194 52
term 196 app 195 2
term 197 app 196 2
term 198 app 197 23
name 108 str 23 "toAddCommMonoid"
term 199 const 108 0
term 200 app 199 2
name 109 str 0 "Ring"
name 110 str 109 "toSemiring"
term 201 const 110 0
term 202 app 201 2
name 111 str 0 "SeminormedRing"
name 112 str 111 "toRing"
term 203 const 112 0
term 204 app 203 2
name 113 str 81 "toSeminormedRing"
term 205 const 113 0
term 206 app 205 2
term 207 app 206 120
term 208 app 204 207
term 209 app 202 208
term 210 app 200 209
term 211 app 198 210
name 114 str 23 "toModule"
term 212 const 114 0
term 213 app 212 2
term 214 app 213 23
term 215 app 211 214
term 216 app 193 215
term 217 app 178 216
term 218 app 146 217
term 219 app 218 143
name 115 str 0 "a"
name 116 str 115 "_@"
name 117 str 116 "_internal"
name 118 str 117 "_hyg"
name 119 num 118 0
term 220 lambda explicit 119 143 53
term 221 app 219 220
name 120 str 0 "EquivLike"
name 121 str 120 "toFunLike"
term 222 const 121 1 1 1
term 223 app 222 217
term 224 app 223 143
term 225 app 224 53
name 122 str 92 "instEquivLike"
term 226 const 122 0 0 0 0
term 227 app 226 2
term 228 app 227 2
term 229 app 228 143
term 230 app 229 53
term 231 app 230 23
term 232 app 231 23
term 233 app 232 31
term 234 app 233 31
term 235 app 234 154
term 236 app 235 154
term 237 app 236 162
term 238 app 237 125
term 239 app 238 177
term 240 app 239 216
term 241 app 225 240
term 242 app 221 241
name 123 str 0 "OrthonormalBasis"
name 124 str 123 "repr"
term 243 const 124 0 0 0
term 244 app 243 52
term 245 app 244 2
term 246 app 245 17
term 247 app 246 143
term 248 app 247 161
term 249 app 248 175
term 250 app 249 107
name 125 str 89 "orthonormalBasisOneI"
term 251 const 125
term 252 app 250 251
term 253 app 242 252
term 254 app 145 253
name 126 str 0 "HMul"
name 127 str 126 "hMul"
term 255 const 127 0 0 0
term 256 forall explicit 119 141 143
term 257 app 255 256
term 258 app 257 256
term 259 app 258 256
name 128 str 0 "instHMul"
term 260 const 128 0
term 261 app 260 256
name 129 str 103 "instMul"
term 262 const 129 0 0
term 263 app 262 141
term 264 lambda explicit 119 141 143
term 265 app 263 264
name 130 str 89 "instMul"
term 266 const 130
term 267 lambda explicit 29 141 266
term 268 app 265 267
term 269 app 261 268
term 270 app 259 269
name 131 str 67 "Topology"
name 132 str 131 "Continuous"
name 133 num 132 1004205705
name 134 str 133 "_hygCtx"
name 135 str 134 "_hyg"
name 136 num 135 26
name 137 str 0 "HPow"
name 138 str 137 "hPow"
term 271 const 138 0 0 0
term 272 app 271 143
term 273 app 272 37
term 274 app 273 143
name 139 str 0 "instHPow"
term 275 const 139 0 0
term 276 app 275 143
term 277 app 276 37
name 140 str 0 "NPow"
name 141 str 140 "toPow"
term 278 const 141 0
term 279 app 278 143
name 142 str 0 "Monoid"
name 143 str 142 "toNPow"
term 280 const 143 0
term 281 app 280 143
name 144 str 23 "toMonoid"
term 282 const 144 0
term 283 app 282 143
name 145 str 89 "instSemiring"
term 284 const 145
term 285 app 283 284
term 286 app 281 285
term 287 app 279 286
term 288 app 277 287
term 289 app 274 288
name 146 str 2 "SourceFiniteFourier"
name 147 str 146 "deckRoot"
term 290 const 147
term 291 bvar 4
term 292 app 290 291
term 293 app 289 292
name 148 str 30 "val"
term 294 const 148
term 295 app 294 291
term 296 bvar 3
term 297 app 295 296
term 298 app 293 297
term 299 lambda explicit 136 141 298
term 300 app 270 299
term 301 app 142 53
term 302 app 301 143
term 303 app 156 53
term 304 app 303 143
term 305 app 304 125
term 306 app 305 162
term 307 app 306 216
term 308 app 307 177
term 309 app 146 308
term 310 app 309 53
term 311 lambda explicit 119 53 143
term 312 app 310 311
term 313 app 222 308
term 314 app 313 53
term 315 app 314 143
term 316 app 228 53
term 317 app 316 143
term 318 app 317 23
term 319 app 318 23
term 320 app 319 31
term 321 app 320 31
term 322 app 321 154
term 323 app 322 154
term 324 app 323 125
term 325 app 324 162
term 326 app 325 216
term 327 app 326 177
term 328 app 315 327
term 329 app 312 328
name 149 str 92 "symm"
term 330 const 149 0 0 0 0
term 331 app 330 2
term 332 app 331 2
term 333 app 332 143
term 334 app 333 53
term 335 app 334 23
term 336 app 335 23
term 337 app 336 31
term 338 app 337 31
term 339 app 338 154
term 340 app 339 154
term 341 app 340 162
term 342 app 341 125
term 343 app 342 177
term 344 app 343 216
term 345 app 344 252
term 346 app 329 345
term 347 app 302 346
name 150 str 33 "val"
term 348 const 150 1
term 349 app 348 53
term 350 app 349 138
term 351 app 347 350
term 352 app 300 351
term 353 app 254 352
term 354 app 353 39
term 355 app 139 354
name 151 str 2 "SourceNativeDiskFibers"
name 152 str 151 "nativeDiskDeckPoint"
name 153 str 152 "_proof_1"
term 356 const 153
term 357 app 356 296
term 358 app 357 134
term 359 app 358 65
term 360 app 359 39
term 361 app 355 360
term 362 lambda explicit 38 70 361
term 363 app 131 362
term 364 forall explicit 31 2 363
term 365 forall explicit 29 40 364
term 366 forall explicit 27 37 365
name 154 str 32 "subtype_mk"
term 367 const 154 0 0
term 368 app 367 53
term 369 app 368 70
term 370 app 369 128
term 371 app 370 129
term 372 app 371 69
term 373 app 140 70
term 374 app 373 143
term 375 app 374 53
term 376 app 153 36
term 377 app 376 36
term 378 app 377 143
term 379 app 378 53
term 380 app 379 162
term 381 app 380 125
term 382 app 381 177
term 383 app 102 39
term 384 forall explicit 29 52 383
term 385 app 181 384
term 386 app 385 23
term 387 app 188 383
term 388 app 124 39
term 389 app 387 388
term 390 lambda explicit 29 52 389
term 391 app 187 390
term 392 app 386 391
term 393 app 392 215
term 394 app 382 393
term 395 app 146 394
term 396 app 395 143
term 397 app 396 220
term 398 app 222 394
term 399 app 398 143
term 400 app 399 53
term 401 app 234 36
term 402 app 401 36
term 403 app 402 162
term 404 app 403 125
term 405 app 404 177
term 406 app 405 393
term 407 app 400 406
term 408 app 397 407
term 409 app 408 252
term 410 app 375 409
term 411 forall explicit 119 70 143
term 412 app 255 411
term 413 app 412 411
term 414 app 413 411
term 415 app 260 411
term 416 app 262 70
term 417 lambda explicit 119 70 143
term 418 app 416 417
term 419 lambda explicit 29 70 266
term 420 app 418 419
term 421 app 415 420
term 422 app 414 421
term 423 app 290 296
term 424 app 289 423
term 425 app 294 296
term 426 app 425 134
term 427 app 424 426
term 428 lambda explicit 136 70 427
term 429 app 422 428
term 430 app 373 53
term 431 app 430 143
term 432 app 377 53
term 433 app 432 143
term 434 app 433 125
term 435 app 434 162
term 436 app 435 393
term 437 app 436 177
term 438 app 146 437
term 439 app 438 53
term 440 app 439 311
term 441 app 222 437
term 442 app 441 53
term 443 app 442 143
term 444 app 321 36
term 445 app 444 36
term 446 app 445 125
term 447 app 446 162
term 448 app 447 393
term 449 app 448 177
term 450 app 443 449
term 451 app 440 450
term 452 app 338 36
term 453 app 452 36
term 454 app 453 162
term 455 app 454 125
term 456 app 455 177
term 457 app 456 393
term 458 app 457 252
term 459 app 451 458
term 460 app 431 459
term 461 app 349 69
term 462 app 460 461
term 463 app 429 462
term 464 app 410 463
term 465 app 372 464
name 155 str 32 "comp"
term 466 const 155 0 0 0
term 467 app 466 70
term 468 app 467 143
term 469 app 468 53
term 470 app 469 129
term 471 app 76 143
term 472 app 78 143
term 473 app 80 143
term 474 app 473 162
term 475 app 472 474
term 476 app 471 475
term 477 app 470 476
term 478 app 477 128
term 479 app 478 463
term 480 app 479 409
name 156 str 92 "continuous"
term 481 const 156 0 0 0 0
term 482 app 481 2
term 483 app 482 2
term 484 app 483 143
term 485 app 484 53
term 486 app 485 23
term 487 app 486 23
term 488 app 487 31
term 489 app 488 31
term 490 app 489 36
term 491 app 490 36
term 492 app 491 162
term 493 app 492 125
term 494 app 493 177
term 495 app 494 393
term 496 app 495 252
term 497 app 480 496
name 157 str 32 "mul"
term 498 const 157 0 0
term 499 app 498 143
term 500 app 499 476
term 501 app 500 266
name 158 str 0 "IsTopologicalSemiring"
name 159 str 158 "toContinuousMul"
term 502 const 159 0
term 503 app 502 143
term 504 app 503 476
name 160 str 0 "NonUnitalNonAssocRing"
name 161 str 160 "toNonUnitalNonAssocSemiring"
term 505 const 161 0
term 506 app 505 143
name 162 str 0 "NonUnitalNonAssocCommRing"
name 163 str 162 "toNonUnitalNonAssocRing"
term 507 const 163 0
term 508 app 507 143
name 164 str 0 "NonUnitalCommRing"
name 165 str 164 "toNonUnitalNonAssocCommRing"
term 509 const 165 0
term 510 app 509 143
name 166 str 89 "instNonUnitalCommRing"
term 511 const 166
term 512 app 510 511
term 513 app 508 512
term 514 app 506 513
term 515 app 504 514
name 167 str 0 "IsTopologicalRing"
name 168 str 167 "toIsTopologicalSemiring"
term 516 const 168 0
term 517 app 516 143
term 518 app 517 476
term 519 app 518 513
name 169 str 0 "IsTopologicalDivisionRing"
name 170 str 169 "toIsTopologicalRing"
term 520 const 170 0
term 521 app 520 143
name 171 str 12 "toDivisionRing"
term 522 const 171 0
term 523 app 522 143
name 172 str 89 "instField"
term 524 const 172
term 525 app 523 524
term 526 app 521 525
term 527 app 526 476
name 173 str 0 "NormedDivisionRing"
name 174 str 173 "to_isTopologicalDivisionRing"
term 528 const 174 0
term 529 app 528 143
name 175 str 14 "toNormedDivisionRing"
term 530 const 175 0
term 531 app 530 143
name 176 str 89 "instNormedField"
term 532 const 176
term 533 app 531 532
term 534 app 529 533
term 535 app 527 534
term 536 app 519 535
term 537 app 515 536
term 538 app 501 537
term 539 app 538 70
term 540 app 539 129
term 541 app 540 428
term 542 app 541 462
name 177 str 0 "continuous_const"
term 543 const 177 0 0
term 544 app 543 70
term 545 app 544 143
term 546 app 545 129
term 547 app 546 476
term 548 app 290 134
term 549 app 289 548
term 550 app 294 134
term 551 app 550 65
term 552 app 549 551
term 553 app 547 552
term 554 app 542 553
term 555 app 467 53
term 556 app 555 143
term 557 app 556 129
term 558 app 557 128
term 559 app 558 476
term 560 app 559 461
term 561 app 560 459
term 562 app 483 53
term 563 app 562 143
term 564 app 563 23
term 565 app 564 23
term 566 app 565 31
term 567 app 566 31
term 568 app 567 36
term 569 app 568 36
term 570 app 569 125
term 571 app 570 162
term 572 app 571 393
term 573 app 572 177
term 574 app 573 458
term 575 app 561 574
name 178 str 0 "continuous_subtype_val"
term 576 const 178 0
term 577 app 576 53
term 578 app 577 128
term 579 app 578 69
term 580 app 575 579
term 581 app 554 580
term 582 app 497 581
term 583 app 465 582
term 584 app 356 134
term 585 app 584 65
term 586 app 585 39
term 587 app 583 586
term 588 lambda explicit 31 2 587
term 589 lambda explicit 29 40 588
term 590 lambda explicit 27 37 589
theorem 26 : 366 := 590 universes family 26
-- "KnotHolonomy.ContractRevision20261109.SourceCapLocalTransitionIndex.nativeDiskDeckPowerMap"
name 179 str 0 "ContinuousMap"
term 591 const 179 0 0
name 180 str 44 "Elem"
term 592 const 180 0
term 593 app 592 55
term 594 app 64 39
term 595 app 593 594
term 596 app 591 595
term 597 app 596 595
term 598 app 73 55
term 599 app 598 69
name 181 str 55 "topologicalSpace"
term 600 const 181 0 0
term 601 app 600 99
term 602 app 601 52
term 603 app 602 102
term 604 app 76 2
term 605 app 78 2
name 182 str 7 "pseudoMetricSpace"
term 606 const 182
term 607 app 605 606
term 608 app 604 607
term 609 lambda explicit 29 52 608
term 610 app 603 609
term 611 app 599 610
term 612 app 597 611
term 613 app 612 611
term 614 forall explicit 31 2 613
term 615 forall explicit 29 40 614
term 616 forall explicit 27 37 615
name 183 str 179 "mk"
term 617 const 183 0 0
term 618 app 617 595
term 619 app 618 595
term 620 app 619 611
term 621 app 620 611
name 184 str 0 "v"
term 622 const 152
term 623 app 622 296
term 624 app 623 134
term 625 app 624 65
term 626 app 625 39
term 627 lambda explicit 184 595 626
term 628 app 621 627
term 629 const 26
term 630 app 629 134
term 631 app 630 65
term 632 app 631 39
term 633 app 628 632
term 634 lambda explicit 31 2 633
term 635 lambda explicit 29 40 634
term 636 lambda explicit 27 37 635
def regular 51 4 : 616 := 636 universes family 4
-- "KnotHolonomy.ContractRevision20261109.SourceCapLocalTransitionIndex.capLocalTransitionIndex_all_normal"
name 185 str 3 "capLocalTransitionIndex_all_normal"
name 186 str 1 "FullContracts20261013"
name 187 str 186 "FloerObjects"
name 188 str 187 "TargetSpectralPoint"
term 637 const 188
name 189 str 0 "d"
name 190 str 2 "SourceEndpointContracts"
name 191 str 190 "SourceWorkingDisk"
term 638 const 191
term 639 app 638 39
name 192 str 0 "hn"
name 193 str 0 "LT"
name 194 str 193 "lt"
term 640 const 194 0
term 641 app 640 37
name 195 str 0 "instLTNat"
term 642 const 195
term 643 app 641 642
term 644 nat 0
term 645 app 46 644
term 646 app 49 644
term 647 app 645 646
term 648 app 643 647
term 649 app 648 39
name 196 str 0 "p"
name 197 str 2 "SourceActualCapNormalCharts"
name 198 str 197 "CapSurface"
term 650 const 198
term 651 app 650 296
name 199 str 0 "q"
term 652 app 650 291
name 200 str 0 "u"
term 653 bvar 5
term 654 app 650 653
term 655 app 592 654
name 201 str 2 "SourceCapLocalChartOverlap"
name 202 str 201 "capLocalChartOverlap"
term 656 const 202
term 657 app 656 653
term 658 app 657 291
term 659 app 658 65
term 660 app 659 39
term 661 app 655 660
name 203 str 2 "SourceActualCapLocalNativeTube"
name 204 str 203 "capLocalNativeRadius"
term 662 const 204
term 663 bvar 6
term 664 app 662 663
term 665 app 664 653
term 666 app 64 665
term 667 app 593 666
name 205 str 0 "Eq"
term 668 const 205 1
term 669 bvar 7
term 670 app 662 669
term 671 app 670 663
term 672 app 64 671
term 673 app 593 672
term 674 app 668 673
name 206 str 0 "Prod"
term 675 const 206 0 0
term 676 app 650 669
term 677 app 592 676
term 678 app 656 669
term 679 app 678 663
term 680 app 679 296
term 681 app 680 134
term 682 app 677 681
term 683 app 675 682
term 684 app 683 673
term 685 app 591 684
term 686 app 685 673
name 207 str 0 "instTopologicalSpaceProd"
term 687 const 207 0 0
term 688 app 687 682
term 689 app 688 673
term 690 app 73 676
term 691 bvar 8
term 692 app 650 691
term 693 app 56 692
term 694 app 58 692
term 695 app 693 694
term 696 app 61 692
term 697 app 695 696
term 698 app 656 691
term 699 app 698 669
term 700 app 699 291
term 701 app 700 296
term 702 app 697 701
term 703 app 702 39
term 704 lambda explicit 38 676 703
term 705 app 690 704
name 208 str 1 "Geometry"
name 209 str 208 "SurfaceGenus"
name 210 str 209 "instTopologicalSpaceCarrier"
term 706 const 210 0
name 211 str 209 "CompactOrientedSurface"
name 212 str 211 "core"
term 707 const 212 0
name 213 str 2 "SourceActualSeifertCap"
name 214 str 213 "sourceCapSurface"
term 708 const 214
term 709 app 708 669
term 710 app 707 709
term 711 app 706 710
term 712 app 705 711
term 713 app 689 712
term 714 app 662 691
term 715 app 714 669
term 716 app 64 715
term 717 app 63 716
term 718 app 717 39
term 719 lambda explicit 38 55 718
term 720 app 598 719
term 721 app 720 610
term 722 app 713 721
term 723 app 686 722
term 724 app 723 721
term 725 app 146 724
term 726 app 725 684
name 215 str 67 "Data"
name 216 str 215 "FunLike"
name 217 str 216 "Basic"
name 218 num 217 2582841819
name 219 str 218 "_hygCtx"
name 220 str 219 "_hyg"
name 221 num 220 11
term 727 app 593 716
term 728 lambda explicit 221 684 727
term 729 app 726 728
name 222 str 179 "instFunLike"
term 730 const 222 0 0
term 731 app 730 684
term 732 app 731 673
term 733 app 732 722
term 734 app 733 721
term 735 app 729 734
name 223 str 201 "capLocalNormalTransition"
term 736 const 223
term 737 app 736 669
term 738 app 737 663
term 739 app 738 653
term 740 app 739 291
term 741 app 740 296
term 742 app 741 134
term 743 app 735 742
name 224 str 206 "mk"
term 744 const 224 0 0
term 745 app 744 682
term 746 app 745 673
term 747 app 746 65
term 748 app 747 39
term 749 app 743 748
term 750 app 674 749
term 751 app 622 653
name 225 str 3 "capLocalTransitionIndex"
term 752 const 225
term 753 app 752 669
term 754 app 753 663
term 755 app 754 653
term 756 app 755 291
term 757 app 756 296
term 758 app 757 134
term 759 app 758 65
term 760 app 751 759
term 761 app 760 671
term 762 app 761 39
term 763 app 750 762
term 764 forall explicit 184 667 763
term 765 forall explicit 200 661 764
term 766 forall explicit 199 652 765
term 767 forall explicit 196 651 766
term 768 forall explicit 192 649 767
term 769 forall explicit 27 37 768
term 770 forall explicit 189 639 769
term 771 forall explicit 38 637 770
term 772 app 38 653
name 226 str 0 "F"
term 773 app 591 727
name 227 str 2 "SourceActualCapCyclicCover"
name 228 str 227 "CapCyclicComplementCover"
term 774 const 228
term 775 app 774 691
term 776 app 775 669
term 777 app 776 663
term 778 app 773 777
term 779 bvar 9
term 780 app 662 779
term 781 app 780 691
term 782 app 64 781
term 783 app 63 782
term 784 app 783 39
term 785 lambda explicit 38 55 784
term 786 app 598 785
term 787 app 786 610
term 788 app 778 787
name 229 str 0 "instTopologicalSpaceQuotient"
term 789 const 229 0
name 230 str 1 "ProofExecution20261113"
name 231 str 230 "ReplayedSectionDisk"
name 232 str 231 "LocalProof"
name 233 str 232 "TauCeti"
name 234 str 233 "UniversalCover"
term 790 const 234 0
name 235 str 213 "SourceCapComplement"
term 791 const 235
term 792 app 791 691
term 793 app 792 669
term 794 app 790 793
name 236 str 208 "SeifertRadialPushIn"
name 237 str 236 "ClosedBall4"
term 795 const 237
term 796 app 73 795
name 238 str 0 "Not"
term 797 const 238
name 239 str 236 "E4"
term 798 const 239
term 799 app 56 798
name 240 str 40 "E4"
term 800 const 240
term 801 app 58 800
term 802 app 799 801
term 803 app 61 800
term 804 app 802 803
name 241 str 213 "sourceCapDivisor"
term 805 const 241
term 806 app 805 779
term 807 app 806 691
term 808 app 804 807
term 809 app 348 798
term 810 app 58 798
term 811 app 799 810
term 812 app 61 798
term 813 app 811 812
name 242 str 0 "Metric"
name 243 str 242 "closedBall"
term 814 const 243 0
term 815 app 814 798
name 244 str 55 "instPseudoMetricSpace"
term 816 const 244 0 0
term 817 app 816 99
term 818 nat 4
term 819 app 46 818
term 820 app 49 818
term 821 app 819 820
term 822 app 38 821
term 823 app 817 822
term 824 lambda explicit 74 822 2
term 825 app 823 824
term 826 app 825 104
term 827 app 106 821
term 828 app 826 827
term 829 lambda explicit 29 822 606
term 830 app 828 829
term 831 app 815 830
term 832 app 45 798
term 833 app 832 644
name 245 str 0 "Zero"
name 246 str 245 "toOfNat0"
term 834 const 246 0
term 835 app 834 798
name 247 str 0 "NegZeroClass"
name 248 str 247 "toZero"
term 836 const 248 0
term 837 app 836 798
name 249 str 0 "SubNegZeroMonoid"
name 250 str 249 "toNegZeroClass"
term 838 const 250 0
term 839 app 838 798
name 251 str 0 "SubtractionMonoid"
name 252 str 251 "toSubNegZeroMonoid"
term 840 const 252 0
term 841 app 840 798
name 253 str 0 "SubtractionCommMonoid"
name 254 str 253 "toSubtractionMonoid"
term 842 const 254 0
term 843 app 842 798
name 255 str 0 "AddCommGroup"
name 256 str 255 "toDivisionAddCommMonoid"
term 844 const 256 0
term 845 app 844 798
name 257 str 101 "instAddCommGroup"
term 846 const 257 0
term 847 app 846 99
term 848 app 824 39
term 849 forall explicit 29 822 848
term 850 app 847 849
term 851 app 185 822
term 852 app 851 824
name 258 str 7 "instAddCommGroup"
term 853 const 258
term 854 lambda explicit 29 822 853
term 855 app 852 854
term 856 app 850 855
term 857 app 845 856
term 858 app 843 857
term 859 app 841 858
term 860 app 839 859
term 861 app 837 860
term 862 app 835 861
term 863 app 833 862
term 864 app 831 863
term 865 app 45 2
term 866 nat 1
term 867 app 865 866
name 259 str 0 "One"
name 260 str 259 "toOfNat1"
term 868 const 260 0
term 869 app 868 2
name 261 str 7 "instOne"
term 870 const 261
term 871 app 869 870
term 872 app 867 871
term 873 app 864 872
term 874 app 813 873
term 875 app 874 39
term 876 lambda explicit 38 798 875
term 877 app 809 876
term 878 app 877 39
term 879 app 808 878
term 880 app 797 879
term 881 lambda explicit 199 795 880
term 882 app 796 881
term 883 app 73 798
term 884 app 883 876
term 885 app 601 822
term 886 app 885 824
term 887 lambda explicit 29 822 608
term 888 app 886 887
term 889 app 884 888
term 890 app 882 889
term 891 app 794 890
name 262 str 2 "SourceActualCapPositiveMeridian"
name 263 str 262 "capMeridianBasepoint"
term 892 const 263
term 893 app 892 691
term 894 app 893 669
term 895 app 891 894
term 896 app 789 895
name 264 str 0 "MulAction"
name 265 str 264 "orbitRel"
term 897 const 265 0 0
name 266 str 0 "FundamentalGroup"
term 898 const 266 0
term 899 app 898 793
term 900 app 899 890
term 901 app 900 894
term 902 app 42 901
term 903 app 791 779
term 904 app 903 691
term 905 app 898 904
term 906 bvar 10
term 907 app 805 906
term 908 app 907 779
term 909 app 804 908
term 910 app 909 878
term 911 app 797 910
term 912 lambda explicit 199 795 911
term 913 app 796 912
term 914 app 913 889
term 915 app 905 914
term 916 app 892 779
term 917 app 916 691
term 918 app 915 917
term 919 app 56 918
name 267 str 0 "Subgroup"
term 920 const 267 0
term 921 app 920 918
name 268 str 0 "CategoryTheory"
name 269 str 268 "End"
name 270 str 269 "group"
term 922 const 270 0 0
name 271 str 0 "FundamentalGroupoid"
term 923 const 271 0
term 924 app 923 904
term 925 app 922 924
name 272 str 271 "instGroupoid"
term 926 const 272 0
term 927 app 926 904
term 928 app 927 914
term 929 app 925 928
name 273 str 271 "mk"
term 930 const 273 0
term 931 app 930 904
term 932 app 931 917
term 933 app 929 932
term 934 app 921 933
term 935 app 919 934
name 274 str 0 "SetLike"
name 275 str 274 "instMembership"
term 936 const 275 0 0
term 937 app 936 934
term 938 app 937 918
name 276 str 267 "instSetLike"
term 939 const 276 0
term 940 app 939 918
term 941 app 940 933
term 942 app 938 941
term 943 app 935 942
name 277 str 227 "capCyclicSubgroup"
term 944 const 277
term 945 app 944 779
term 946 app 945 691
term 947 app 946 669
term 948 app 943 947
term 949 app 948 39
term 950 lambda explicit 38 901 949
term 951 app 902 950
term 952 app 897 951
term 953 app 952 895
name 278 str 267 "toGroup"
term 954 const 278 0
term 955 app 954 901
term 956 app 923 793
term 957 app 922 956
term 958 app 926 793
term 959 app 958 890
term 960 app 957 959
term 961 app 930 793
term 962 app 961 894
term 963 app 960 962
term 964 app 955 963
term 965 app 944 691
term 966 app 965 669
term 967 app 966 663
term 968 app 964 967
term 969 app 953 968
name 279 str 267 "instMulActionSubtypeMem"
term 970 const 279 0 0
term 971 app 970 901
term 972 app 971 895
term 973 app 972 963
name 280 str 234 "instMulActionFundamentalGroup"
term 974 const 280 0
term 975 app 974 793
term 976 app 975 890
term 977 app 976 894
term 978 app 973 977
term 979 app 978 967
term 980 app 969 979
term 981 app 896 980
name 281 str 234 "instTopologicalSpaceUniversalCover"
term 982 const 281 0
term 983 app 982 793
term 984 app 983 890
term 985 app 984 894
term 986 app 981 985
term 987 app 788 986
name 282 str 179 "comp"
term 988 const 282 0 0 0
term 989 app 988 727
name 283 str 2 "SourceActualCapLocalBaseRetraction"
name 284 str 283 "CapLocalPuncturedParameters"
term 990 const 284
term 991 app 990 691
term 992 app 991 669
term 993 app 992 291
term 994 app 989 993
term 995 app 994 777
term 996 app 995 787
term 997 app 592 692
name 285 str 2 "SourceActualCapContractibleCharts"
name 286 str 285 "capContractibleChart"
term 998 const 286
term 999 app 998 691
term 1000 app 999 669
term 1001 app 1000 291
term 1002 app 997 1001
term 1003 app 687 1002
term 1004 app 1003 727
term 1005 app 73 692
term 1006 app 650 779
term 1007 app 56 1006
term 1008 app 58 1006
term 1009 app 1007 1008
term 1010 app 61 1006
term 1011 app 1009 1010
term 1012 app 998 779
term 1013 app 1012 691
term 1014 app 1013 653
term 1015 app 1011 1014
term 1016 app 1015 39
term 1017 lambda explicit 38 692 1016
term 1018 app 1005 1017
term 1019 app 708 691
term 1020 app 707 1019
term 1021 app 706 1020
term 1022 app 1018 1021
term 1023 app 1004 1022
term 1024 app 1023 787
term 1025 app 996 1024
term 1026 app 1025 986
name 287 str 2 "SourceCapLocalNativeLift"
name 288 str 287 "capLocalNativeLift"
term 1027 const 288
term 1028 app 1027 691
term 1029 app 1028 669
term 1030 app 1029 663
term 1031 app 1030 291
term 1032 app 1026 1031
term 1033 app 617 727
term 1034 app 1033 993
term 1035 app 1034 787
term 1036 app 1035 1024
name 289 str 0 "w"
term 1037 app 592 1006
term 1038 app 1037 1014
term 1039 app 744 1038
term 1040 app 593 782
term 1041 app 1039 1040
term 1042 app 656 779
term 1043 app 1042 691
term 1044 app 1043 653
term 1045 app 1044 291
term 1046 app 1037 1045
term 1047 app 591 1046
term 1048 app 1047 1038
term 1049 app 73 1006
term 1050 app 650 906
term 1051 app 56 1050
term 1052 app 58 1050
term 1053 app 1051 1052
term 1054 app 61 1050
term 1055 app 1053 1054
term 1056 app 656 906
term 1057 app 1056 779
term 1058 app 1057 663
term 1059 app 1058 653
term 1060 app 1055 1059
term 1061 app 1060 39
term 1062 lambda explicit 38 1006 1061
term 1063 app 1049 1062
term 1064 app 708 779
term 1065 app 707 1064
term 1066 app 706 1065
term 1067 app 1063 1066
term 1068 app 1048 1067
term 1069 app 998 906
term 1070 app 1069 779
term 1071 app 1070 663
term 1072 app 1055 1071
term 1073 app 1072 39
term 1074 lambda explicit 38 1006 1073
term 1075 app 1049 1074
term 1076 app 1075 1066
term 1077 app 1068 1076
term 1078 app 146 1077
term 1079 app 1078 1046
term 1080 app 592 1050
term 1081 app 1080 1071
term 1082 lambda explicit 221 1046 1081
term 1083 app 1079 1082
term 1084 app 730 1046
term 1085 app 1084 1038
term 1086 app 1085 1067
term 1087 app 1086 1076
term 1088 app 1083 1087
name 290 str 201 "capLocalOverlapLeft"
term 1089 const 290
term 1090 app 1089 779
term 1091 app 1090 691
term 1092 app 1091 653
term 1093 app 1092 291
term 1094 app 1088 1093
term 1095 app 1094 296
term 1096 app 1041 1095
term 1097 app 1096 39
term 1098 lambda explicit 289 727 1097
term 1099 app 1036 1098
name 291 str 32 "prodMk"
term 1100 const 291 0 0 0
term 1101 app 1100 1002
term 1102 app 1101 727
term 1103 app 1102 727
term 1104 app 1103 1022
term 1105 app 1104 787
term 1106 app 1105 787
term 1107 lambda explicit 136 727 1095
term 1108 app 1106 1107
term 1109 lambda explicit 289 727 39
term 1110 app 1108 1109
term 1111 app 543 727
term 1112 app 1111 1002
term 1113 app 1112 787
term 1114 app 1113 1022
term 1115 app 997 701
term 1116 app 591 1115
term 1117 app 1116 1002
term 1118 app 1011 1045
term 1119 app 1118 39
term 1120 lambda explicit 38 692 1119
term 1121 app 1005 1120
term 1122 app 1121 1021
term 1123 app 1117 1122
term 1124 app 1123 1022
term 1125 app 146 1124
term 1126 app 1125 1115
term 1127 lambda explicit 221 1115 1038
term 1128 app 1126 1127
term 1129 app 730 1115
term 1130 app 1129 1002
term 1131 app 1130 1122
term 1132 app 1131 1022
term 1133 app 1128 1132
term 1134 app 1089 691
term 1135 app 1134 669
term 1136 app 1135 291
term 1137 app 1136 296
term 1138 app 1133 1137
term 1139 app 1138 134
term 1140 app 1114 1139
term 1141 app 1110 1140
name 292 str 0 "continuous_id"
term 1142 const 292 0
term 1143 app 1142 727
term 1144 app 1143 787
term 1145 app 1141 1144
term 1146 app 1099 1145
term 1147 app 1032 1146
name 293 str 0 "G"
term 1148 app 591 1040
term 1149 app 774 779
term 1150 app 1149 691
term 1151 app 1150 669
term 1152 app 1148 1151
term 1153 app 662 906
term 1154 app 1153 779
term 1155 app 64 1154
term 1156 app 63 1155
term 1157 app 1156 39
term 1158 lambda explicit 38 55 1157
term 1159 app 598 1158
term 1160 app 1159 610
term 1161 app 1152 1160
term 1162 app 790 904
term 1163 app 1162 914
term 1164 app 1163 917
term 1165 app 789 1164
term 1166 app 42 918
term 1167 app 791 906
term 1168 app 1167 779
term 1169 app 898 1168
term 1170 bvar 11
term 1171 app 805 1170
term 1172 app 1171 906
term 1173 app 804 1172
term 1174 app 1173 878
term 1175 app 797 1174
term 1176 lambda explicit 199 795 1175
term 1177 app 796 1176
term 1178 app 1177 889
term 1179 app 1169 1178
term 1180 app 892 906
term 1181 app 1180 779
term 1182 app 1179 1181
term 1183 app 56 1182
term 1184 app 920 1182
term 1185 app 923 1168
term 1186 app 922 1185
term 1187 app 926 1168
term 1188 app 1187 1178
term 1189 app 1186 1188
term 1190 app 930 1168
term 1191 app 1190 1181
term 1192 app 1189 1191
term 1193 app 1184 1192
term 1194 app 1183 1193
term 1195 app 936 1193
term 1196 app 1195 1182
term 1197 app 939 1182
term 1198 app 1197 1192
term 1199 app 1196 1198
term 1200 app 1194 1199
term 1201 app 944 906
term 1202 app 1201 779
term 1203 app 1202 691
term 1204 app 1200 1203
term 1205 app 1204 39
term 1206 lambda explicit 38 918 1205
term 1207 app 1166 1206
term 1208 app 897 1207
term 1209 app 1208 1164
term 1210 app 954 918
term 1211 app 1210 933
term 1212 app 1211 947
term 1213 app 1209 1212
term 1214 app 970 918
term 1215 app 1214 1164
term 1216 app 1215 933
term 1217 app 974 904
term 1218 app 1217 914
term 1219 app 1218 917
term 1220 app 1216 1219
term 1221 app 1220 947
term 1222 app 1213 1221
term 1223 app 1165 1222
term 1224 app 982 904
term 1225 app 1224 914
term 1226 app 1225 917
term 1227 app 1223 1226
term 1228 app 1161 1227
term 1229 app 988 1040
term 1230 app 990 779
term 1231 app 1230 691
term 1232 app 1231 291
term 1233 app 1229 1232
term 1234 app 1233 1151
term 1235 app 1234 1160
term 1236 app 1013 291
term 1237 app 1037 1236
term 1238 app 687 1237
term 1239 app 1238 1040
term 1240 app 1070 653
term 1241 app 1055 1240
term 1242 app 1241 39
term 1243 lambda explicit 38 1006 1242
term 1244 app 1049 1243
term 1245 app 1244 1066
term 1246 app 1239 1245
term 1247 app 1246 1160
term 1248 app 1235 1247
term 1249 app 1248 1227
term 1250 app 1027 779
term 1251 app 1250 691
term 1252 app 1251 669
term 1253 app 1252 291
term 1254 app 1249 1253
term 1255 app 617 1040
term 1256 app 1255 1232
term 1257 app 1256 1160
term 1258 app 1257 1247
term 1259 app 1080 1240
term 1260 app 744 1259
term 1261 app 593 1155
term 1262 app 1260 1261
term 1263 app 1080 1059
term 1264 app 591 1263
term 1265 app 1264 1259
term 1266 app 73 1050
term 1267 app 650 1170
term 1268 app 56 1267
term 1269 app 58 1267
term 1270 app 1268 1269
term 1271 app 61 1267
term 1272 app 1270 1271
term 1273 app 656 1170
term 1274 app 1273 906
term 1275 app 1274 669
term 1276 app 1275 663
term 1277 app 1272 1276
term 1278 app 1277 39
term 1279 lambda explicit 38 1050 1278
term 1280 app 1266 1279
term 1281 app 708 906
term 1282 app 707 1281
term 1283 app 706 1282
term 1284 app 1280 1283
term 1285 app 1265 1284
term 1286 app 998 1170
term 1287 app 1286 906
term 1288 app 1287 663
term 1289 app 1272 1288
term 1290 app 1289 39
term 1291 lambda explicit 38 1050 1290
term 1292 app 1266 1291
term 1293 app 1292 1283
term 1294 app 1285 1293
term 1295 app 146 1294
term 1296 app 1295 1263
term 1297 app 592 1267
term 1298 app 1297 1288
term 1299 lambda explicit 221 1263 1298
term 1300 app 1296 1299
term 1301 app 730 1263
term 1302 app 1301 1259
term 1303 app 1302 1284
term 1304 app 1303 1293
term 1305 app 1300 1304
name 294 str 201 "capLocalOverlapRight"
term 1306 const 294
term 1307 app 1306 906
term 1308 app 1307 779
term 1309 app 1308 663
term 1310 app 1309 653
term 1311 app 1305 1310
term 1312 app 1311 291
term 1313 app 1262 1312
term 1314 app 591 1261
term 1315 app 1314 1261
term 1316 app 662 1170
term 1317 app 1316 906
term 1318 app 64 1317
term 1319 app 63 1318
term 1320 app 1319 39
term 1321 lambda explicit 38 55 1320
term 1322 app 598 1321
term 1323 app 1322 610
term 1324 app 1315 1323
term 1325 app 1324 1323
term 1326 app 146 1325
term 1327 app 1326 1261
term 1328 app 593 1318
term 1329 lambda explicit 221 1261 1328
term 1330 app 1327 1329
term 1331 app 730 1261
term 1332 app 1331 1261
term 1333 app 1332 1323
term 1334 app 1333 1323
term 1335 app 1330 1334
term 1336 const 4
term 1337 app 1336 691
term 1338 app 1337 134
term 1339 app 1338 1154
term 1340 app 1335 1339
term 1341 app 1340 39
term 1342 app 1313 1341
term 1343 lambda explicit 289 1040 1342
term 1344 app 1258 1343
term 1345 app 1100 1237
term 1346 app 1345 1040
term 1347 app 1346 1040
term 1348 app 1347 1245
term 1349 app 1348 1160
term 1350 app 1349 1160
term 1351 lambda explicit 136 1040 1312
term 1352 app 1350 1351
term 1353 app 1148 1040
term 1354 app 1353 1160
term 1355 app 1354 1160
term 1356 app 146 1355
term 1357 app 1356 1040
term 1358 lambda explicit 221 1040 1261
term 1359 app 1357 1358
term 1360 app 730 1040
term 1361 app 1360 1040
term 1362 app 1361 1160
term 1363 app 1362 1160
term 1364 app 1359 1363
term 1365 app 1336 669
term 1366 app 1365 65
term 1367 app 1366 781
term 1368 app 1364 1367
term 1369 app 1352 1368
term 1370 app 543 1040
term 1371 app 1370 1237
term 1372 app 1371 1160
term 1373 app 1372 1245
term 1374 app 1047 1237
term 1375 app 1374 1067
term 1376 app 1375 1245
term 1377 app 146 1376
term 1378 app 1377 1046
term 1379 lambda explicit 221 1046 1259
term 1380 app 1378 1379
term 1381 app 1084 1237
term 1382 app 1381 1067
term 1383 app 1382 1245
term 1384 app 1380 1383
term 1385 app 1306 779
term 1386 app 1385 691
term 1387 app 1386 653
term 1388 app 1387 291
term 1389 app 1384 1388
term 1390 app 1389 296
term 1391 app 1373 1390
term 1392 app 1369 1391
name 295 str 179 "continuous"
term 1393 const 295 0 0
term 1394 app 1393 1040
term 1395 app 1394 1040
term 1396 app 1395 1160
term 1397 app 1396 1160
term 1398 app 1397 1367
term 1399 app 1392 1398
term 1400 app 1344 1399
term 1401 app 1254 1400
name 296 str 0 "hproj"
term 1402 app 791 1170
term 1403 app 1402 906
term 1404 forall explicit 119 1261 1403
term 1405 app 668 1404
term 1406 app 140 1261
term 1407 app 774 906
term 1408 app 1407 779
term 1409 app 1408 691
term 1410 app 1406 1409
term 1411 app 1410 1168
name 297 str 227 "capCyclicCoverProjection"
term 1412 const 297
term 1413 app 1412 906
term 1414 app 1413 779
term 1415 app 1414 691
term 1416 app 1411 1415
term 1417 app 1314 1409
term 1418 app 1417 1323
term 1419 app 790 1168
term 1420 app 1419 1178
term 1421 app 1420 1181
term 1422 app 789 1421
term 1423 app 42 1182
term 1424 app 898 1403
term 1425 bvar 12
term 1426 app 805 1425
term 1427 app 1426 1170
term 1428 app 804 1427
term 1429 app 1428 878
term 1430 app 797 1429
term 1431 lambda explicit 199 795 1430
term 1432 app 796 1431
term 1433 app 1432 889
term 1434 app 1424 1433
term 1435 app 892 1170
term 1436 app 1435 906
term 1437 app 1434 1436
term 1438 app 56 1437
term 1439 app 920 1437
term 1440 app 923 1403
term 1441 app 922 1440
term 1442 app 926 1403
term 1443 app 1442 1433
term 1444 app 1441 1443
term 1445 app 930 1403
term 1446 app 1445 1436
term 1447 app 1444 1446
term 1448 app 1439 1447
term 1449 app 1438 1448
term 1450 app 936 1448
term 1451 app 1450 1437
term 1452 app 939 1437
term 1453 app 1452 1447
term 1454 app 1451 1453
term 1455 app 1449 1454
term 1456 app 944 1170
term 1457 app 1456 906
term 1458 app 1457 779
term 1459 app 1455 1458
term 1460 app 1459 39
term 1461 lambda explicit 38 1182 1460
term 1462 app 1423 1461
term 1463 app 897 1462
term 1464 app 1463 1421
term 1465 app 954 1182
term 1466 app 1465 1192
term 1467 app 1466 1203
term 1468 app 1464 1467
term 1469 app 970 1182
term 1470 app 1469 1421
term 1471 app 1470 1192
term 1472 app 974 1168
term 1473 app 1472 1178
term 1474 app 1473 1181
term 1475 app 1471 1474
term 1476 app 1475 1203
term 1477 app 1468 1476
term 1478 app 1422 1477
term 1479 app 982 1168
term 1480 app 1479 1178
term 1481 app 1480 1181
term 1482 app 1478 1481
term 1483 app 1418 1482
term 1484 app 146 1483
term 1485 app 1484 1261
term 1486 app 774 1170
term 1487 app 1486 906
term 1488 app 1487 779
term 1489 lambda explicit 221 1261 1488
term 1490 app 1485 1489
term 1491 app 1331 1409
term 1492 app 1491 1323
term 1493 app 1492 1482
term 1494 app 1490 1493
term 1495 app 1494 65
term 1496 app 1416 1495
term 1497 app 1405 1496
term 1498 app 1494 39
term 1499 app 1416 1498
term 1500 app 1497 1499
name 298 str 0 "funext"
term 1501 const 298 1 1
term 1502 app 1501 1261
term 1503 lambda explicit 38 1261 1403
term 1504 app 1502 1503
term 1505 app 1504 1496
term 1506 app 1505 1499
name 299 str 0 "id"
term 1507 const 299 0
term 1508 app 668 1403
term 1509 app 140 1328
term 1510 app 1509 1488
term 1511 app 1510 1403
term 1512 app 1412 1170
term 1513 app 1512 906
term 1514 app 1513 779
term 1515 app 1511 1514
term 1516 app 591 1328
term 1517 app 1516 1488
term 1518 app 662 1425
term 1519 app 1518 1170
term 1520 app 64 1519
term 1521 app 63 1520
term 1522 app 1521 39
term 1523 lambda explicit 38 55 1522
term 1524 app 598 1523
term 1525 app 1524 610
term 1526 app 1517 1525
term 1527 app 790 1403
term 1528 app 1527 1433
term 1529 app 1528 1436
term 1530 app 789 1529
term 1531 app 42 1437
term 1532 app 791 1425
term 1533 app 1532 1170
term 1534 app 898 1533
term 1535 bvar 13
term 1536 app 805 1535
term 1537 app 1536 1425
term 1538 app 804 1537
term 1539 app 1538 878
term 1540 app 797 1539
term 1541 lambda explicit 199 795 1540
term 1542 app 796 1541
term 1543 app 1542 889
term 1544 app 1534 1543
term 1545 app 892 1425
term 1546 app 1545 1170
term 1547 app 1544 1546
term 1548 app 56 1547
term 1549 app 920 1547
term 1550 app 923 1533
term 1551 app 922 1550
term 1552 app 926 1533
term 1553 app 1552 1543
term 1554 app 1551 1553
term 1555 app 930 1533
term 1556 app 1555 1546
term 1557 app 1554 1556
term 1558 app 1549 1557
term 1559 app 1548 1558
term 1560 app 936 1558
term 1561 app 1560 1547
term 1562 app 939 1547
term 1563 app 1562 1557
term 1564 app 1561 1563
term 1565 app 1559 1564
term 1566 app 944 1425
term 1567 app 1566 1170
term 1568 app 1567 906
term 1569 app 1565 1568
term 1570 app 1569 39
term 1571 lambda explicit 38 1437 1570
term 1572 app 1531 1571
term 1573 app 897 1572
term 1574 app 1573 1529
term 1575 app 954 1437
term 1576 app 1575 1447
term 1577 app 1576 1458
term 1578 app 1574 1577
term 1579 app 970 1437
term 1580 app 1579 1529
term 1581 app 1580 1447
term 1582 app 974 1403
term 1583 app 1582 1433
term 1584 app 1583 1436
term 1585 app 1581 1584
term 1586 app 1585 1458
term 1587 app 1578 1586
term 1588 app 1530 1587
term 1589 app 982 1403
term 1590 app 1589 1433
term 1591 app 1590 1436
term 1592 app 1588 1591
term 1593 app 1526 1592
term 1594 app 146 1593
term 1595 app 1594 1328
term 1596 app 774 1425
term 1597 app 1596 1170
term 1598 app 1597 906
term 1599 lambda explicit 221 1328 1598
term 1600 app 1595 1599
term 1601 app 730 1328
term 1602 app 1601 1488
term 1603 app 1602 1525
term 1604 app 1603 1592
term 1605 app 1600 1604
term 1606 app 1605 134
term 1607 app 1515 1606
term 1608 app 1607 39
term 1609 app 1508 1608
term 1610 app 1605 65
term 1611 app 1515 1610
term 1612 app 1611 39
term 1613 app 1609 1612
term 1614 app 1507 1613
name 300 str 205 "mpr"
term 1615 const 300 0
term 1616 app 990 1170
term 1617 app 1616 906
term 1618 app 1617 669
term 1619 app 591 1618
term 1620 app 1619 1488
term 1621 app 1287 669
term 1622 app 1297 1621
term 1623 app 687 1622
term 1624 app 1623 1328
term 1625 app 73 1267
term 1626 app 650 1425
term 1627 app 56 1626
term 1628 app 58 1626
term 1629 app 1627 1628
term 1630 app 61 1626
term 1631 app 1629 1630
term 1632 app 998 1425
term 1633 app 1632 1170
term 1634 app 1633 691
term 1635 app 1631 1634
term 1636 app 1635 39
term 1637 lambda explicit 38 1267 1636
term 1638 app 1625 1637
term 1639 app 708 1170
term 1640 app 707 1639
term 1641 app 706 1640
term 1642 app 1638 1641
term 1643 app 1624 1642
term 1644 app 1643 1525
term 1645 app 1620 1644
term 1646 app 1645 1592
term 1647 app 146 1646
term 1648 app 1647 1618
term 1649 lambda explicit 221 1618 1598
term 1650 app 1648 1649
term 1651 app 730 1618
term 1652 app 1651 1488
term 1653 app 1652 1644
term 1654 app 1653 1592
term 1655 app 1650 1654
term 1656 app 1027 1170
term 1657 app 1656 906
term 1658 app 1657 779
term 1659 app 1658 669
term 1660 app 1655 1659
term 1661 app 744 1622
term 1662 app 1661 1328
term 1663 app 1297 1276
term 1664 app 591 1663
term 1665 app 1664 1622
term 1666 app 656 1425
term 1667 app 1666 1170
term 1668 app 1667 691
term 1669 app 1668 669
term 1670 app 1631 1669
term 1671 app 1670 39
term 1672 lambda explicit 38 1267 1671
term 1673 app 1625 1672
term 1674 app 1673 1641
term 1675 app 1665 1674
term 1676 app 1675 1642
term 1677 app 146 1676
term 1678 app 1677 1663
term 1679 app 592 1626
term 1680 app 1679 1634
term 1681 lambda explicit 221 1663 1680
term 1682 app 1678 1681
term 1683 app 730 1663
term 1684 app 1683 1622
term 1685 app 1684 1674
term 1686 app 1685 1642
term 1687 app 1682 1686
term 1688 app 1089 1170
term 1689 app 1688 906
term 1690 app 1689 669
term 1691 app 1690 663
term 1692 app 1687 1691
term 1693 app 1692 653
term 1694 app 1662 1693
term 1695 app 1694 39
term 1696 app 1660 1695
term 1697 app 1514 1696
term 1698 app 1508 1697
term 1699 app 1617 663
term 1700 app 591 1699
term 1701 app 1700 1488
term 1702 app 687 1298
term 1703 app 1702 1328
term 1704 app 1633 669
term 1705 app 1631 1704
term 1706 app 1705 39
term 1707 lambda explicit 38 1267 1706
term 1708 app 1625 1707
term 1709 app 1708 1641
term 1710 app 1703 1709
term 1711 app 1710 1525
term 1712 app 1701 1711
term 1713 app 1712 1592
term 1714 app 146 1713
term 1715 app 1714 1699
term 1716 lambda explicit 221 1699 1598
term 1717 app 1715 1716
term 1718 app 730 1699
term 1719 app 1718 1488
term 1720 app 1719 1711
term 1721 app 1720 1592
term 1722 app 1717 1721
term 1723 app 1658 663
term 1724 app 1722 1723
term 1725 app 744 1298
term 1726 app 1725 1328
term 1727 app 1664 1298
term 1728 app 1727 1674
term 1729 app 1728 1709
term 1730 app 146 1729
term 1731 app 1730 1663
term 1732 app 1679 1704
term 1733 lambda explicit 221 1663 1732
term 1734 app 1731 1733
term 1735 app 1683 1298
term 1736 app 1735 1674
term 1737 app 1736 1709
term 1738 app 1734 1737
term 1739 app 1306 1170
term 1740 app 1739 906
term 1741 app 1740 669
term 1742 app 1741 663
term 1743 app 1738 1742
term 1744 app 1743 653
term 1745 app 1726 1744
term 1746 app 622 779
term 1747 app 1746 296
term 1748 app 1747 1317
term 1749 app 1748 39
term 1750 app 1745 1749
term 1751 app 1724 1750
term 1752 app 1514 1751
term 1753 app 1698 1752
term 1754 app 1615 1753
term 1755 app 1619 1403
term 1756 app 1755 1644
term 1757 app 1756 1433
term 1758 app 146 1757
term 1759 app 1758 1618
term 1760 lambda explicit 221 1618 1533
term 1761 app 1759 1760
term 1762 app 1651 1403
term 1763 app 1762 1644
term 1764 app 1763 1433
term 1765 app 1761 1764
name 301 str 2 "SourceCapLocalCoverCharacter"
name 302 str 301 "capLocalCoveredTube"
term 1766 const 302
term 1767 app 1766 1170
term 1768 app 1767 906
term 1769 app 1768 779
term 1770 app 1769 669
term 1771 app 1765 1770
term 1772 app 1771 1695
term 1773 app 1508 1772
term 1774 app 1773 1752
term 1775 app 1754 1774
term 1776 sort 0
term 1777 app 668 1776
term 1778 app 1777 1753
term 1779 app 1778 1774
term 1780 app 1507 1779
name 303 str 0 "congrArg"
term 1781 const 303 1 1
term 1782 app 1781 1403
term 1783 app 1782 1776
term 1784 app 1783 1697
term 1785 app 1784 1772
name 304 str 0 "_a"
term 1786 app 668 1533
term 1787 app 1786 39
term 1788 app 1412 1425
term 1789 app 1788 1170
term 1790 app 1789 906
term 1791 app 990 1425
term 1792 app 1791 1170
term 1793 app 1792 669
term 1794 app 591 1793
term 1795 app 1794 1598
term 1796 app 687 1732
term 1797 app 593 1520
term 1798 app 1796 1797
term 1799 app 73 1626
term 1800 app 650 1535
term 1801 app 56 1800
term 1802 app 58 1800
term 1803 app 1801 1802
term 1804 app 61 1800
term 1805 app 1803 1804
term 1806 app 998 1535
term 1807 app 1806 1425
term 1808 app 1807 691
term 1809 app 1805 1808
term 1810 app 1809 39
term 1811 lambda explicit 38 1626 1810
term 1812 app 1799 1811
term 1813 app 708 1425
term 1814 app 707 1813
term 1815 app 706 1814
term 1816 app 1812 1815
term 1817 app 1798 1816
term 1818 app 662 1535
term 1819 app 1818 1425
term 1820 app 64 1819
term 1821 app 63 1820
term 1822 app 1821 39
term 1823 lambda explicit 38 55 1822
term 1824 app 598 1823
term 1825 app 1824 610
term 1826 app 1817 1825
term 1827 app 1795 1826
term 1828 app 790 1533
term 1829 app 1828 1543
term 1830 app 1829 1546
term 1831 app 789 1830
term 1832 app 42 1547
term 1833 app 791 1535
term 1834 app 1833 1425
term 1835 app 898 1834
term 1836 bvar 14
term 1837 app 805 1836
term 1838 app 1837 1535
term 1839 app 804 1838
term 1840 app 1839 878
term 1841 app 797 1840
term 1842 lambda explicit 199 795 1841
term 1843 app 796 1842
term 1844 app 1843 889
term 1845 app 1835 1844
term 1846 app 892 1535
term 1847 app 1846 1425
term 1848 app 1845 1847
term 1849 app 56 1848
term 1850 app 920 1848
term 1851 app 923 1834
term 1852 app 922 1851
term 1853 app 926 1834
term 1854 app 1853 1844
term 1855 app 1852 1854
term 1856 app 930 1834
term 1857 app 1856 1847
term 1858 app 1855 1857
term 1859 app 1850 1858
term 1860 app 1849 1859
term 1861 app 936 1859
term 1862 app 1861 1848
term 1863 app 939 1848
term 1864 app 1863 1858
term 1865 app 1862 1864
term 1866 app 1860 1865
term 1867 app 944 1535
term 1868 app 1867 1425
term 1869 app 1868 1170
term 1870 app 1866 1869
term 1871 app 1870 39
term 1872 lambda explicit 38 1547 1871
term 1873 app 1832 1872
term 1874 app 897 1873
term 1875 app 1874 1830
term 1876 app 954 1547
term 1877 app 1876 1557
term 1878 app 1877 1568
term 1879 app 1875 1878
term 1880 app 970 1547
term 1881 app 1880 1830
term 1882 app 1881 1557
term 1883 app 974 1533
term 1884 app 1883 1543
term 1885 app 1884 1546
term 1886 app 1882 1885
term 1887 app 1886 1568
term 1888 app 1879 1887
term 1889 app 1831 1888
term 1890 app 982 1533
term 1891 app 1890 1543
term 1892 app 1891 1546
term 1893 app 1889 1892
term 1894 app 1827 1893
term 1895 app 146 1894
term 1896 app 1895 1793
term 1897 app 774 1535
term 1898 app 1897 1425
term 1899 app 1898 1170
term 1900 lambda explicit 221 1793 1899
term 1901 app 1896 1900
term 1902 app 730 1793
term 1903 app 1902 1598
term 1904 app 1903 1826
term 1905 app 1904 1893
term 1906 app 1901 1905
term 1907 app 1027 1425
term 1908 app 1907 1170
term 1909 app 1908 906
term 1910 app 1909 669
term 1911 app 1906 1910
term 1912 app 744 1732
term 1913 app 1912 1797
term 1914 app 1679 1669
term 1915 app 591 1914
term 1916 app 1915 1732
term 1917 app 656 1535
term 1918 app 1917 1425
term 1919 app 1918 779
term 1920 app 1919 691
term 1921 app 1805 1920
term 1922 app 1921 39
term 1923 lambda explicit 38 1626 1922
term 1924 app 1799 1923
term 1925 app 1924 1815
term 1926 app 1916 1925
term 1927 app 1926 1816
term 1928 app 146 1927
term 1929 app 1928 1914
term 1930 app 592 1800
term 1931 app 1930 1808
term 1932 lambda explicit 221 1914 1931
term 1933 app 1929 1932
term 1934 app 730 1914
term 1935 app 1934 1732
term 1936 app 1935 1925
term 1937 app 1936 1816
term 1938 app 1933 1937
term 1939 app 1306 1425
term 1940 app 1939 1170
term 1941 app 1940 691
term 1942 app 1941 669
term 1943 app 1938 1942
term 1944 app 1943 663
term 1945 app 1913 1944
term 1946 app 622 906
term 1947 app 1946 291
term 1948 app 1947 1519
term 1949 app 1948 65
term 1950 app 1945 1949
term 1951 app 1911 1950
term 1952 app 1790 1951
term 1953 app 1787 1952
term 1954 lambda explicit 304 1403 1953
term 1955 app 1785 1954
name 305 str 287 "capLocalNativeLift_projection"
term 1956 const 305
term 1957 app 1956 1170
term 1958 app 1957 906
term 1959 app 1958 779
term 1960 app 1959 669
term 1961 app 1960 1695
term 1962 app 1955 1961
term 1963 app 1780 1962
term 1964 app 1775 1963
term 1965 app 1615 1774
term 1966 app 1700 1403
term 1967 app 1966 1711
term 1968 app 1967 1433
term 1969 app 146 1968
term 1970 app 1969 1699
term 1971 lambda explicit 221 1699 1533
term 1972 app 1970 1971
term 1973 app 1718 1403
term 1974 app 1973 1711
term 1975 app 1974 1433
term 1976 app 1972 1975
term 1977 app 1769 663
term 1978 app 1976 1977
term 1979 app 1978 1750
term 1980 app 1773 1979
term 1981 app 1965 1980
term 1982 app 1777 1774
term 1983 app 1982 1980
term 1984 app 1507 1983
term 1985 app 1783 1752
term 1986 app 1985 1979
term 1987 app 1792 691
term 1988 app 591 1987
term 1989 app 1988 1533
term 1990 app 687 1680
term 1991 app 1990 1797
term 1992 app 1807 779
term 1993 app 1805 1992
term 1994 app 1993 39
term 1995 lambda explicit 38 1626 1994
term 1996 app 1799 1995
term 1997 app 1996 1815
term 1998 app 1991 1997
term 1999 app 1998 1825
term 2000 app 1989 1999
term 2001 app 2000 1543
term 2002 app 146 2001
term 2003 app 2002 1987
term 2004 lambda explicit 221 1987 1834
term 2005 app 2003 2004
term 2006 app 730 1987
term 2007 app 2006 1533
term 2008 app 2007 1999
term 2009 app 2008 1543
term 2010 app 2005 2009
term 2011 app 1766 1425
term 2012 app 2011 1170
term 2013 app 2012 906
term 2014 app 2013 691
term 2015 app 2010 2014
term 2016 app 744 1680
term 2017 app 2016 1797
term 2018 app 1915 1680
term 2019 app 2018 1925
term 2020 app 2019 1997
term 2021 app 146 2020
term 2022 app 2021 1914
term 2023 app 1930 1992
term 2024 lambda explicit 221 1914 2023
term 2025 app 2022 2024
term 2026 app 1934 1680
term 2027 app 2026 1925
term 2028 app 2027 1997
term 2029 app 2025 2028
term 2030 app 1089 1425
term 2031 app 2030 1170
term 2032 app 2031 691
term 2033 app 2032 669
term 2034 app 2029 2033
term 2035 app 2034 663
term 2036 app 2017 2035
term 2037 app 2036 65
term 2038 app 2015 2037
term 2039 app 1786 2038
term 2040 app 2039 39
term 2041 lambda explicit 304 1403 2040
term 2042 app 1986 2041
term 2043 app 1959 663
term 2044 app 2043 1750
term 2045 app 2042 2044
term 2046 app 1984 2045
term 2047 app 1981 2046
name 306 str 0 "Iff"
name 307 str 306 "mpr"
term 2048 const 307
term 2049 app 675 1622
term 2050 app 2049 1328
term 2051 app 591 2050
term 2052 app 2051 1403
term 2053 app 2052 1644
term 2054 app 2053 1433
term 2055 app 146 2054
term 2056 app 2055 2050
term 2057 lambda explicit 221 2050 1533
term 2058 app 2056 2057
term 2059 app 730 2050
term 2060 app 2059 1403
term 2061 app 2060 1644
term 2062 app 2061 1433
term 2063 app 2058 2062
name 308 str 203 "capLocalNativePuncturedTube"
term 2064 const 308
term 2065 app 2064 1170
term 2066 app 2065 906
term 2067 app 2066 669
term 2068 app 2063 2067
term 2069 app 1619 2050
term 2070 app 2069 1644
term 2071 app 2070 1644
term 2072 app 146 2071
term 2073 app 2072 1618
term 2074 app 675 1680
term 2075 app 2074 1797
term 2076 lambda explicit 221 1618 2075
term 2077 app 2073 2076
term 2078 app 1651 2050
term 2079 app 2078 1644
term 2080 app 2079 1644
term 2081 app 2077 2080
name 309 str 301 "capLocalProductCover"
term 2082 const 309
term 2083 app 2082 1170
term 2084 app 2083 906
term 2085 app 2084 779
term 2086 app 2085 669
term 2087 app 2081 2086
term 2088 app 2087 1695
term 2089 app 2068 2088
term 2090 app 1508 2089
term 2091 app 675 1298
term 2092 app 2091 1328
term 2093 app 591 2092
term 2094 app 2093 1403
term 2095 app 2094 1711
term 2096 app 2095 1433
term 2097 app 146 2096
term 2098 app 2097 2092
term 2099 lambda explicit 221 2092 1533
term 2100 app 2098 2099
term 2101 app 730 2092
term 2102 app 2101 1403
term 2103 app 2102 1711
term 2104 app 2103 1433
term 2105 app 2100 2104
term 2106 app 2066 663
term 2107 app 2105 2106
term 2108 app 1700 2092
term 2109 app 2108 1711
term 2110 app 2109 1711
term 2111 app 146 2110
term 2112 app 2111 1699
term 2113 app 675 1732
term 2114 app 2113 1797
term 2115 lambda explicit 221 1699 2114
term 2116 app 2112 2115
term 2117 app 1718 2092
term 2118 app 2117 1711
term 2119 app 2118 1711
term 2120 app 2116 2119
term 2121 app 2085 663
term 2122 app 2120 2121
term 2123 app 2122 1750
term 2124 app 2107 2123
term 2125 app 2090 2124
term 2126 app 2048 2125
name 310 str 0 "And"
term 2127 const 310
term 2128 app 668 1267
term 2129 app 348 1267
term 2130 app 2129 1637
name 311 str 206 "fst"
term 2131 const 311 0 0
term 2132 app 2131 1622
term 2133 app 2132 1328
term 2134 app 2133 2088
term 2135 app 2130 2134
term 2136 app 2128 2135
term 2137 app 2129 1707
term 2138 app 2131 1298
term 2139 app 2138 1328
term 2140 app 2139 2123
term 2141 app 2137 2140
term 2142 app 2136 2141
term 2143 app 2127 2142
term 2144 app 668 1328
name 312 str 206 "snd"
term 2145 const 312 0 0
term 2146 app 2145 1622
term 2147 app 2146 1328
term 2148 app 2147 2088
term 2149 app 2144 2148
term 2150 app 2145 1298
term 2151 app 2150 1328
term 2152 app 2151 2123
term 2153 app 2149 2152
term 2154 app 2143 2153
term 2155 app 2126 2154
name 313 str 201 "capLocalNativePuncturedTube_eq_iff"
term 2156 const 313
term 2157 app 2156 1170
term 2158 app 2157 906
term 2159 app 2158 669
term 2160 app 2159 663
term 2161 app 2160 2088
term 2162 app 2161 2123
term 2163 app 2155 2162
name 314 str 310 "intro"
term 2164 const 314
term 2165 app 2164 2142
term 2166 app 2165 2153
name 315 str 0 "rfl"
term 2167 const 315 1
term 2168 app 2167 1267
term 2169 app 2168 2135
term 2170 app 2166 2169
name 316 str 33 "ext"
term 2171 const 316 1
term 2172 app 2171 55
term 2173 app 2172 1319
term 2174 app 2173 2148
term 2175 app 2174 2152
name 317 str 205 "symm"
term 2176 const 317 1
term 2177 app 2176 55
name 318 str 39 "Development"
name 319 str 318 "SingularAnalysis"
name 320 str 319 "NormalCone"
name 321 str 320 "coverMap"
term 2178 const 321
term 2179 app 2178 779
name 322 str 2 "SourceNativeAngleCoverDeck"
name 323 str 322 "nativeDeckPower"
term 2180 const 323
term 2181 app 2180 779
term 2182 app 2181 296
term 2183 app 348 55
term 2184 app 2183 1523
term 2185 app 2184 39
term 2186 app 2182 2185
term 2187 app 2179 2186
term 2188 app 2177 2187
term 2189 app 2179 2185
term 2190 app 2188 2189
name 324 str 322 "nativeDeckPower_cover"
term 2191 const 324
term 2192 app 2191 779
term 2193 app 2192 691
term 2194 app 2193 296
term 2195 app 2194 2185
term 2196 app 2190 2195
term 2197 app 2175 2196
term 2198 app 2170 2197
term 2199 app 2163 2198
term 2200 app 2047 2199
term 2201 app 1964 2200
term 2202 app 1614 2201
term 2203 lambda explicit 289 1261 2202
term 2204 app 1506 2203
name 325 str 0 "hbase"
term 2205 app 668 1488
name 326 str 2 "SourceCapLocalMeridianWinding"
name 327 str 326 "capLocalMeridianNormal"
term 2206 const 327
term 2207 app 2206 1170
term 2208 app 2207 906
term 2209 app 1606 2208
term 2210 app 2205 2209
term 2211 app 1610 2208
term 2212 app 2210 2211
name 328 str 0 "h"
term 2213 app 2131 1663
term 2214 app 2213 1328
term 2215 app 744 1663
term 2216 app 2215 1328
term 2217 app 2216 653
term 2218 app 2217 2208
term 2219 app 2214 2218
term 2220 app 1743 2219
term 2221 app 1726 2220
term 2222 app 675 1663
term 2223 app 2222 1328
term 2224 app 591 2223
term 2225 app 2224 1328
term 2226 app 687 1663
term 2227 app 2226 1328
term 2228 app 2227 1674
term 2229 app 2228 1525
term 2230 app 2225 2229
term 2231 app 2230 1525
term 2232 app 146 2231
term 2233 app 2232 2223
term 2234 lambda explicit 221 2223 1797
term 2235 app 2233 2234
term 2236 app 730 2223
term 2237 app 2236 1328
term 2238 app 2237 2229
term 2239 app 2238 1525
term 2240 app 2235 2239
term 2241 app 736 1170
term 2242 app 2241 906
term 2243 app 2242 779
term 2244 app 2243 691
term 2245 app 2244 669
term 2246 app 2245 663
term 2247 app 2240 2246
term 2248 app 2247 2218
term 2249 app 2221 2248
term 2250 app 1724 2249
term 2251 app 2205 2250
term 2252 app 2224 1618
term 2253 app 2252 2229
term 2254 app 2253 1644
term 2255 app 146 2254
term 2256 app 2255 2223
term 2257 lambda explicit 221 2223 1987
term 2258 app 2256 2257
term 2259 app 2236 1618
term 2260 app 2259 2229
term 2261 app 2260 1644
term 2262 app 2258 2261
name 329 str 201 "capLocalOverlapPuncturedLeft"
term 2263 const 329
term 2264 app 2263 1170
term 2265 app 2264 906
term 2266 app 2265 669
term 2267 app 2266 663
term 2268 app 2262 2267
term 2269 app 2268 2218
term 2270 app 1660 2269
term 2271 app 2251 2270
name 330 str 201 "capLocalNormalTransition_lift"
term 2272 const 330
term 2273 app 2272 1170
term 2274 app 2273 906
term 2275 app 2274 779
term 2276 app 2275 691
term 2277 app 2276 669
term 2278 app 2277 663
term 2279 app 2278 2218
term 2280 app 2176 1598
term 2281 app 2131 1914
term 2282 app 2281 1797
term 2283 app 744 1914
term 2284 app 2283 1797
term 2285 app 2284 663
term 2286 app 2206 1425
term 2287 app 2286 1170
term 2288 app 2285 2287
term 2289 app 2282 2288
term 2290 app 1943 2289
term 2291 app 1913 2290
term 2292 app 752 1425
term 2293 app 2292 1170
term 2294 app 2293 906
term 2295 app 2294 779
term 2296 app 2295 691
term 2297 app 2296 669
term 2298 app 2297 663
term 2299 app 1946 2298
term 2300 app 2299 1519
term 2301 app 2300 2287
term 2302 app 2291 2301
term 2303 app 1911 2302
term 2304 app 2280 2303
term 2305 app 1988 1598
term 2306 app 2305 1999
term 2307 app 2306 1893
term 2308 app 146 2307
term 2309 app 2308 1987
term 2310 lambda explicit 221 1987 1899
term 2311 app 2309 2310
term 2312 app 2006 1598
term 2313 app 2312 1999
term 2314 app 2313 1893
term 2315 app 2311 2314
term 2316 app 1909 691
term 2317 app 2315 2316
term 2318 app 675 1914
term 2319 app 2318 1797
term 2320 app 591 2319
term 2321 app 2320 1987
term 2322 app 687 1914
term 2323 app 2322 1797
term 2324 app 2323 1925
term 2325 app 2324 1825
term 2326 app 2321 2325
term 2327 app 2326 1999
term 2328 app 146 2327
term 2329 app 2328 2319
term 2330 app 990 1535
term 2331 app 2330 1425
term 2332 app 2331 779
term 2333 lambda explicit 221 2319 2332
term 2334 app 2329 2333
term 2335 app 730 2319
term 2336 app 2335 1987
term 2337 app 2336 2325
term 2338 app 2337 1999
term 2339 app 2334 2338
term 2340 app 2263 1425
term 2341 app 2340 1170
term 2342 app 2341 691
term 2343 app 2342 669
term 2344 app 2339 2343
term 2345 app 2344 2288
term 2346 app 2317 2345
term 2347 app 2304 2346
name 331 str 205 "mp"
term 2348 const 331 0
term 2349 app 668 1598
term 2350 app 2320 1797
term 2351 app 2350 2325
term 2352 app 2351 1825
term 2353 app 146 2352
term 2354 app 2353 2319
term 2355 app 593 1820
term 2356 lambda explicit 221 2319 2355
term 2357 app 2354 2356
term 2358 app 2335 1797
term 2359 app 2358 2325
term 2360 app 2359 1825
term 2361 app 2357 2360
term 2362 app 736 1425
term 2363 app 2362 1170
term 2364 app 2363 906
term 2365 app 2364 779
term 2366 app 2365 691
term 2367 app 2366 669
term 2368 app 2361 2367
term 2369 app 2368 2288
term 2370 app 2291 2369
term 2371 app 1911 2370
term 2372 app 2349 2371
term 2373 app 2372 2346
term 2374 app 2348 2373
term 2375 app 2349 2303
term 2376 app 2375 2346
term 2377 app 2374 2376
term 2378 app 1781 1797
term 2379 app 2378 1776
term 2380 app 2379 2369
term 2381 app 2380 2301
term 2382 app 668 1899
term 2383 app 2331 691
term 2384 app 591 2383
term 2385 app 2384 1899
term 2386 app 687 1931
term 2387 app 2386 2355
term 2388 app 73 1800
term 2389 app 650 1836
term 2390 app 56 2389
term 2391 app 58 2389
term 2392 app 2390 2391
term 2393 app 61 2389
term 2394 app 2392 2393
term 2395 app 998 1836
term 2396 app 2395 1535
term 2397 app 2396 779
term 2398 app 2394 2397
term 2399 app 2398 39
term 2400 lambda explicit 38 1800 2399
term 2401 app 2388 2400
term 2402 app 708 1535
term 2403 app 707 2402
term 2404 app 706 2403
term 2405 app 2401 2404
term 2406 app 2387 2405
term 2407 app 662 1836
term 2408 app 2407 1535
term 2409 app 64 2408
term 2410 app 63 2409
term 2411 app 2410 39
term 2412 lambda explicit 38 55 2411
term 2413 app 598 2412
term 2414 app 2413 610
term 2415 app 2406 2414
term 2416 app 2385 2415
term 2417 app 790 1834
term 2418 app 2417 1844
term 2419 app 2418 1847
term 2420 app 789 2419
term 2421 app 42 1848
term 2422 app 791 1836
term 2423 app 2422 1535
term 2424 app 898 2423
term 2425 bvar 15
term 2426 app 805 2425
term 2427 app 2426 1836
term 2428 app 804 2427
term 2429 app 2428 878
term 2430 app 797 2429
term 2431 lambda explicit 199 795 2430
term 2432 app 796 2431
term 2433 app 2432 889
term 2434 app 2424 2433
term 2435 app 892 1836
term 2436 app 2435 1535
term 2437 app 2434 2436
term 2438 app 56 2437
term 2439 app 920 2437
term 2440 app 923 2423
term 2441 app 922 2440
term 2442 app 926 2423
term 2443 app 2442 2433
term 2444 app 2441 2443
term 2445 app 930 2423
term 2446 app 2445 2436
term 2447 app 2444 2446
term 2448 app 2439 2447
term 2449 app 2438 2448
term 2450 app 936 2448
term 2451 app 2450 2437
term 2452 app 939 2437
term 2453 app 2452 2447
term 2454 app 2451 2453
term 2455 app 2449 2454
term 2456 app 944 1836
term 2457 app 2456 1535
term 2458 app 2457 1425
term 2459 app 2455 2458
term 2460 app 2459 39
term 2461 lambda explicit 38 1848 2460
term 2462 app 2421 2461
term 2463 app 897 2462
term 2464 app 2463 2419
term 2465 app 954 1848
term 2466 app 2465 1858
term 2467 app 2466 1869
term 2468 app 2464 2467
term 2469 app 970 1848
term 2470 app 2469 2419
term 2471 app 2470 1858
term 2472 app 974 1834
term 2473 app 2472 1844
term 2474 app 2473 1847
term 2475 app 2471 2474
term 2476 app 2475 1869
term 2477 app 2468 2476
term 2478 app 2420 2477
term 2479 app 982 1834
term 2480 app 2479 1844
term 2481 app 2480 1847
term 2482 app 2478 2481
term 2483 app 2416 2482
term 2484 app 146 2483
term 2485 app 2484 2383
term 2486 app 774 1836
term 2487 app 2486 1535
term 2488 app 2487 1425
term 2489 lambda explicit 221 2383 2488
term 2490 app 2485 2489
term 2491 app 730 2383
term 2492 app 2491 1899
term 2493 app 2492 2415
term 2494 app 2493 2482
term 2495 app 2490 2494
term 2496 app 1027 1535
term 2497 app 2496 1425
term 2498 app 2497 1170
term 2499 app 2498 691
term 2500 app 2495 2499
term 2501 app 744 1931
term 2502 app 2501 2355
term 2503 app 1930 1920
term 2504 app 591 2503
term 2505 app 2504 1931
term 2506 app 656 1836
term 2507 app 2506 1535
term 2508 app 2507 906
term 2509 app 2508 779
term 2510 app 2394 2509
term 2511 app 2510 39
term 2512 lambda explicit 38 1800 2511
term 2513 app 2388 2512
term 2514 app 2513 2404
term 2515 app 2505 2514
term 2516 app 2515 2405
term 2517 app 146 2516
term 2518 app 2517 2503
term 2519 app 592 2389
term 2520 app 2519 2397
term 2521 lambda explicit 221 2503 2520
term 2522 app 2518 2521
term 2523 app 730 2503
term 2524 app 2523 1931
term 2525 app 2524 2514
term 2526 app 2525 2405
term 2527 app 2522 2526
term 2528 app 1306 1535
term 2529 app 2528 1425
term 2530 app 2529 779
term 2531 app 2530 691
term 2532 app 2527 2531
term 2533 app 2131 2503
term 2534 app 2533 2355
term 2535 app 744 2503
term 2536 app 2535 2355
term 2537 app 2536 669
term 2538 app 2206 1535
term 2539 app 2538 1425
term 2540 app 2537 2539
term 2541 app 2534 2540
term 2542 app 2532 2541
term 2543 app 2502 2542
term 2544 app 2543 39
term 2545 app 2500 2544
term 2546 app 2382 2545
term 2547 app 591 2332
term 2548 app 2547 1899
term 2549 app 687 2023
term 2550 app 2549 2355
term 2551 app 2396 906
term 2552 app 2394 2551
term 2553 app 2552 39
term 2554 lambda explicit 38 1800 2553
term 2555 app 2388 2554
term 2556 app 2555 2404
term 2557 app 2550 2556
term 2558 app 2557 2414
term 2559 app 2548 2558
term 2560 app 2559 2482
term 2561 app 146 2560
term 2562 app 2561 2332
term 2563 lambda explicit 221 2332 2488
term 2564 app 2562 2563
term 2565 app 730 2332
term 2566 app 2565 1899
term 2567 app 2566 2558
term 2568 app 2567 2482
term 2569 app 2564 2568
term 2570 app 2498 779
term 2571 app 2569 2570
term 2572 app 675 2503
term 2573 app 2572 2355
term 2574 app 591 2573
term 2575 app 2574 2332
term 2576 app 687 2503
term 2577 app 2576 2355
term 2578 app 2577 2514
term 2579 app 2578 2414
term 2580 app 2575 2579
term 2581 app 2580 2558
term 2582 app 146 2581
term 2583 app 2582 2573
term 2584 app 990 1836
term 2585 app 2584 1535
term 2586 app 2585 906
term 2587 lambda explicit 221 2573 2586
term 2588 app 2583 2587
term 2589 app 730 2573
term 2590 app 2589 2332
term 2591 app 2590 2579
term 2592 app 2591 2558
term 2593 app 2588 2592
term 2594 app 2263 1535
term 2595 app 2594 1425
term 2596 app 2595 779
term 2597 app 2596 691
term 2598 app 2593 2597
term 2599 app 2598 2540
term 2600 app 2571 2599
term 2601 app 2546 2600
term 2602 lambda explicit 304 1797 2601
term 2603 app 2381 2602
name 332 str 3 "capLocalTransitionIndex_reference"
term 2604 const 332
term 2605 app 2604 1425
term 2606 app 2605 1170
term 2607 app 2606 906
term 2608 app 2607 779
term 2609 app 2608 691
term 2610 app 2609 669
term 2611 app 2610 663
term 2612 app 2603 2611
term 2613 app 2377 2612
term 2614 app 2613 39
term 2615 app 2347 2614
term 2616 let true 328 2271 2279 2615
name 333 str 0 "he"
term 2617 forall explicit 119 1797 1899
term 2618 app 668 2617
term 2619 app 591 1797
term 2620 app 2619 1598
term 2621 app 2620 1825
term 2622 app 2621 1893
term 2623 app 146 2622
term 2624 app 2623 1797
term 2625 lambda explicit 221 1797 1899
term 2626 app 2624 2625
term 2627 app 730 1797
term 2628 app 2627 1598
term 2629 app 2628 1825
term 2630 app 2629 1893
term 2631 app 2626 2630
term 2632 app 2631 296
term 2633 app 2618 2632
term 2634 app 2631 134
term 2635 app 2633 2634
name 334 str 0 "IsCoveringMap"
name 335 str 334 "eq_of_comp_eq"
term 2636 const 335 0 0 0
term 2637 app 2636 1598
term 2638 app 2637 1533
term 2639 app 2638 1893
term 2640 app 2639 1543
term 2641 app 2640 1790
name 336 str 227 "capCyclicCoverProjection_isCovering"
term 2642 const 336
term 2643 app 2642 1425
term 2644 app 2643 1170
term 2645 app 2644 906
term 2646 app 2641 2645
term 2647 app 2646 1797
term 2648 app 2647 1825
term 2649 app 2648 2632
term 2650 app 2649 2634
name 337 str 0 "ConnectedSpace"
name 338 str 337 "toPreconnectedSpace"
term 2651 const 338 0
term 2652 app 2651 1797
term 2653 app 2652 1825
name 339 str 0 "PathConnectedSpace"
name 340 str 339 "connectedSpace"
term 2654 const 340 0
term 2655 app 2654 1797
term 2656 app 2655 1825
name 341 str 287 "nativeDisk_pathConnected"
term 2657 const 341
term 2658 app 2657 1519
term 2659 app 2658 2287
term 2660 app 2656 2659
term 2661 app 2653 2660
term 2662 app 2650 2661
term 2663 app 1393 1797
term 2664 app 2663 1598
term 2665 app 2664 1825
term 2666 app 2665 1893
term 2667 app 2666 296
term 2668 app 2662 2667
term 2669 app 2666 134
term 2670 app 2668 2669
term 2671 app 2670 65
term 2672 app 2671 2287
term 2673 app 2672 39
name 342 str 0 "hl"
term 2674 app 2537 663
term 2675 app 2534 2674
term 2676 app 2532 2675
term 2677 app 2502 2676
term 2678 app 2574 2355
term 2679 app 2678 2579
term 2680 app 2679 2414
term 2681 app 146 2680
term 2682 app 2681 2573
term 2683 app 593 2409
term 2684 lambda explicit 221 2573 2683
term 2685 app 2682 2684
term 2686 app 2589 2355
term 2687 app 2686 2579
term 2688 app 2687 2414
term 2689 app 2685 2688
term 2690 app 736 1535
term 2691 app 2690 1425
term 2692 app 2691 1170
term 2693 app 2692 906
term 2694 app 2693 779
term 2695 app 2694 691
term 2696 app 2689 2695
term 2697 app 2696 2674
term 2698 app 2677 2697
term 2699 app 2500 2698
term 2700 app 2382 2699
term 2701 app 591 2355
term 2702 app 2701 1899
term 2703 app 2702 2414
term 2704 app 2703 2482
term 2705 app 146 2704
term 2706 app 2705 2355
term 2707 lambda explicit 221 2355 2488
term 2708 app 2706 2707
term 2709 app 730 2355
term 2710 app 2709 1899
term 2711 app 2710 2414
term 2712 app 2711 2482
term 2713 app 2708 2712
term 2714 app 2713 296
term 2715 app 2714 663
term 2716 app 2700 2715
name 343 str 205 "trans"
term 2717 const 343 1
term 2718 app 2717 1899
term 2719 app 2718 2699
term 2720 app 2598 2674
term 2721 app 2571 2720
term 2722 app 2719 2721
term 2723 app 2722 2715
term 2724 app 2272 1535
term 2725 app 2724 1425
term 2726 app 2725 1170
term 2727 app 2726 906
term 2728 app 2727 779
term 2729 app 2728 691
term 2730 app 2729 2674
term 2731 app 2723 2730
name 344 str 0 "congrFun"
term 2732 const 344 1 1
term 2733 app 2732 2355
term 2734 lambda explicit 38 2355 2488
term 2735 app 2733 2734
term 2736 app 2713 291
term 2737 app 2735 2736
term 2738 app 2737 2714
term 2739 app 2738 39
term 2740 app 2739 663
term 2741 app 2731 2740
term 2742 app 675 2520
term 2743 app 2742 2683
term 2744 app 1781 2743
term 2745 app 2744 2683
term 2746 app 744 2520
term 2747 app 2746 2683
term 2748 app 2519 2509
term 2749 app 591 2748
term 2750 app 2749 2520
term 2751 app 73 2389
term 2752 app 650 2425
term 2753 app 56 2752
term 2754 app 58 2752
term 2755 app 2753 2754
term 2756 app 61 2752
term 2757 app 2755 2756
term 2758 app 656 2425
term 2759 app 2758 1836
term 2760 app 2759 1170
term 2761 app 2760 906
term 2762 app 2757 2761
term 2763 app 2762 39
term 2764 lambda explicit 38 2389 2763
term 2765 app 2751 2764
term 2766 app 708 1836
term 2767 app 707 2766
term 2768 app 706 2767
term 2769 app 2765 2768
term 2770 app 2750 2769
term 2771 app 998 2425
term 2772 app 2771 1836
term 2773 app 2772 906
term 2774 app 2757 2773
term 2775 app 2774 39
term 2776 lambda explicit 38 2389 2775
term 2777 app 2751 2776
term 2778 app 2777 2768
term 2779 app 2770 2778
term 2780 app 146 2779
term 2781 app 2780 2748
term 2782 app 592 2752
term 2783 app 2782 2773
term 2784 lambda explicit 221 2748 2783
term 2785 app 2781 2784
term 2786 app 730 2748
term 2787 app 2786 2520
term 2788 app 2787 2769
term 2789 app 2788 2778
term 2790 app 2785 2789
term 2791 app 1306 1836
term 2792 app 2791 1535
term 2793 app 2792 906
term 2794 app 2793 779
term 2795 app 2790 2794
term 2796 app 2131 2748
term 2797 app 2796 2683
term 2798 app 744 2748
term 2799 app 2798 2683
term 2800 app 2799 691
term 2801 app 2800 669
term 2802 app 2797 2801
term 2803 app 2795 2802
term 2804 app 2747 2803
term 2805 app 675 2748
term 2806 app 2805 2683
term 2807 app 591 2806
term 2808 app 2807 2683
term 2809 app 687 2748
term 2810 app 2809 2683
term 2811 app 2810 2769
term 2812 app 662 2425
term 2813 app 2812 1836
term 2814 app 64 2813
term 2815 app 63 2814
term 2816 app 2815 39
term 2817 lambda explicit 38 55 2816
term 2818 app 598 2817
term 2819 app 2818 610
term 2820 app 2811 2819
term 2821 app 2808 2820
term 2822 app 2821 2819
term 2823 app 146 2822
term 2824 app 2823 2806
term 2825 app 593 2814
term 2826 lambda explicit 221 2806 2825
term 2827 app 2824 2826
term 2828 app 730 2806
term 2829 app 2828 2683
term 2830 app 2829 2820
term 2831 app 2830 2819
term 2832 app 2827 2831
term 2833 app 736 1836
term 2834 app 2833 1535
term 2835 app 2834 1425
term 2836 app 2835 1170
term 2837 app 2836 906
term 2838 app 2837 779
term 2839 app 2832 2838
term 2840 app 2839 2801
term 2841 app 2804 2840
term 2842 app 2745 2841
term 2843 app 591 2683
term 2844 app 2585 779
term 2845 app 2843 2844
term 2846 app 2845 2819
term 2847 app 687 2520
term 2848 app 2847 2683
term 2849 app 2848 2778
term 2850 app 2849 2819
term 2851 app 2846 2850
term 2852 app 146 2851
term 2853 app 2852 2683
term 2854 app 990 2425
term 2855 app 2854 1836
term 2856 app 2855 906
term 2857 lambda explicit 221 2683 2856
term 2858 app 2853 2857
term 2859 app 730 2683
term 2860 app 2859 2844
term 2861 app 2860 2819
term 2862 app 2861 2850
term 2863 app 2858 2862
term 2864 app 617 2683
term 2865 app 2864 2844
term 2866 app 2865 2819
term 2867 app 2866 2850
term 2868 app 744 2783
term 2869 app 2868 2825
term 2870 app 2782 2761
term 2871 app 591 2870
term 2872 app 2871 2783
term 2873 app 73 2752
term 2874 bvar 16
term 2875 app 650 2874
term 2876 app 56 2875
term 2877 app 58 2875
term 2878 app 2876 2877
term 2879 app 61 2875
term 2880 app 2878 2879
term 2881 app 656 2874
term 2882 app 2881 2425
term 2883 app 2882 1425
term 2884 app 2883 1170
term 2885 app 2880 2884
term 2886 app 2885 39
term 2887 lambda explicit 38 2752 2886
term 2888 app 2873 2887
term 2889 app 708 2425
term 2890 app 707 2889
term 2891 app 706 2890
term 2892 app 2888 2891
term 2893 app 2872 2892
term 2894 app 998 2874
term 2895 app 2894 2425
term 2896 app 2895 1170
term 2897 app 2880 2896
term 2898 app 2897 39
term 2899 lambda explicit 38 2752 2898
term 2900 app 2873 2899
term 2901 app 2900 2891
term 2902 app 2893 2901
term 2903 app 146 2902
term 2904 app 2903 2870
term 2905 app 592 2875
term 2906 app 2905 2896
term 2907 lambda explicit 221 2870 2906
term 2908 app 2904 2907
term 2909 app 730 2870
term 2910 app 2909 2783
term 2911 app 2910 2892
term 2912 app 2911 2901
term 2913 app 2908 2912
term 2914 app 1306 2425
term 2915 app 2914 1836
term 2916 app 2915 1170
term 2917 app 2916 906
term 2918 app 2913 2917
term 2919 app 2918 779
term 2920 app 2869 2919
term 2921 app 591 2825
term 2922 app 2921 2825
term 2923 app 662 2874
term 2924 app 2923 2425
term 2925 app 64 2924
term 2926 app 63 2925
term 2927 app 2926 39
term 2928 lambda explicit 38 55 2927
term 2929 app 598 2928
term 2930 app 2929 610
term 2931 app 2922 2930
term 2932 app 2931 2930
term 2933 app 146 2932
term 2934 app 2933 2825
term 2935 app 593 2925
term 2936 lambda explicit 221 2825 2935
term 2937 app 2934 2936
term 2938 app 730 2825
term 2939 app 2938 2825
term 2940 app 2939 2930
term 2941 app 2940 2930
term 2942 app 2937 2941
term 2943 app 1336 1535
term 2944 app 2943 669
term 2945 app 2944 2813
term 2946 app 2942 2945
term 2947 app 2946 39
term 2948 app 2920 2947
term 2949 lambda explicit 289 2683 2948
term 2950 app 2867 2949
term 2951 app 1100 2520
term 2952 app 2951 2683
term 2953 app 2952 2683
term 2954 app 2953 2778
term 2955 app 2954 2819
term 2956 app 2955 2819
term 2957 lambda explicit 136 2683 2919
term 2958 app 2956 2957
term 2959 app 2843 2683
term 2960 app 2959 2819
term 2961 app 2960 2819
term 2962 app 146 2961
term 2963 app 2962 2683
term 2964 lambda explicit 221 2683 2825
term 2965 app 2963 2964
term 2966 app 2859 2683
term 2967 app 2966 2819
term 2968 app 2967 2819
term 2969 app 2965 2968
term 2970 app 1336 1425
term 2971 app 2970 663
term 2972 app 2971 2408
term 2973 app 2969 2972
term 2974 app 2958 2973
term 2975 app 543 2683
term 2976 app 2975 2520
term 2977 app 2976 2819
term 2978 app 2977 2778
term 2979 app 2795 691
term 2980 app 2978 2979
term 2981 app 2974 2980
term 2982 app 1393 2683
term 2983 app 2982 2683
term 2984 app 2983 2819
term 2985 app 2984 2819
term 2986 app 2985 2972
term 2987 app 2981 2986
term 2988 app 2950 2987
term 2989 app 2863 2988
term 2990 app 2989 669
term 2991 app 2842 2990
term 2992 app 2145 2520
term 2993 app 2992 2683
term 2994 app 2991 2993
name 345 str 2 "SourceCapLocalNativeEquivalence"
name 346 str 345 "capLocalNativeLift_injective"
term 2995 const 346
term 2996 app 2995 1836
term 2997 app 2996 1535
term 2998 app 2997 1425
term 2999 app 2998 1170
term 3000 app 2999 779
term 3001 app 3000 2841
term 3002 app 3001 2990
term 3003 app 3002 39
term 3004 app 2994 3003
term 3005 let true 342 2716 2741 3004
term 3006 let true 333 2635 2673 3005
term 3007 let true 325 2212 2616 3006
term 3008 let true 296 1500 2204 3007
term 3009 let false 293 1228 1401 3008
term 3010 let false 226 987 1147 3009
term 3011 let false 29 772 759 3010
term 3012 lambda explicit 184 667 3011
term 3013 lambda explicit 200 661 3012
term 3014 lambda explicit 199 652 3013
term 3015 lambda explicit 196 651 3014
term 3016 lambda explicit 192 649 3015
term 3017 lambda explicit 27 37 3016
term 3018 lambda explicit 189 639 3017
term 3019 lambda explicit 38 637 3018
theorem 185 : 771 := 3019 universes family 185
"###


namespace KnotHolonomy.ProofExecution20261113.ReplayedSectionCapIndex
private theorem checkedCap0 :
  ∀ (x : _root_.KnotHolonomy.FullContracts20261013.FloerObjects.TargetSpectralPoint)
    (d : _root_.KnotHolonomy.ContractRevision20261109.SourceEndpointContracts.SourceWorkingDisk x) (n : Nat) (hn : 0 < n)
    (p q : (@_root_.KnotHolonomy.ContractRevision20261109.SourceActualCapNormalCharts.CapSurface x))
    (u : Set.Elem (@_root_.KnotHolonomy.ContractRevision20261109.SourceCapLocalChartOverlap.capLocalChartOverlap x d p q))
    (v : Set.Elem (@_root_.KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover.puncturedNativeDisk
      (@_root_.KnotHolonomy.ContractRevision20261109.SourceActualCapLocalNativeTube.capLocalNativeRadius x d))),
  (@_root_.KnotHolonomy.ContractRevision20261109.SourceCapLocalChartOverlap.capLocalNormalTransition x d n hn p q)
      (u, v) =
    @_root_.KnotHolonomy.ContractRevision20261109.SourceNativeDiskFibers.nativeDiskDeckPoint n
      (@_root_.KnotHolonomy.ContractRevision20261109.SourceCapLocalTransitionIndex.capLocalTransitionIndex x d n hn p q u)
      (@_root_.KnotHolonomy.ContractRevision20261109.SourceActualCapLocalNativeTube.capLocalNativeRadius x d) v := _root_.KnotHolonomy.ContractRevision20261109.SourceCapLocalTransitionIndex.capLocalTransitionIndex_all_normal
end KnotHolonomy.ProofExecution20261113.ReplayedSectionCapIndex
