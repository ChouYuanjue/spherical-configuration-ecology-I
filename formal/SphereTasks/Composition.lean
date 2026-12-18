import SphereTasks.Part1A
import SphereTasks.Part1B
import SphereTasks.Part1C
import SphereTasks.Part1TamAngles
import SphereTasks.Part1TamBase
import SphereTasks.Part1TamCases
import SphereTasks.Part1TamGraph
import SphereTasks.Part1TamLocal
import SphereTasks.Part2
import SphereTasks.Part3
import SphereTasks.Part4
import SphereTasks.Part5
import SphereTasks.Part5B
import SphereTasks.Part5C
import SphereTasks.Part6
import SphereTasks.Part6B
import SphereTasks.Part7
import SphereTasks.Part8AB
import SphereTasks.Part8C
import SphereTasks.Part8D
import SphereTasks.Part8E
import SphereTasks.Finals
import SphereProofs.M113
import SphereProofs.M159
import SphereProofs.M169
import SphereProofs.M177
import SphereProofs.M186
import SphereProofs.M187
import SphereProofs.M188
import SphereProofs.M189
import SphereProofs.M518
import SphereProofs.M519
import SphereProofs.M557
import SphereProofs.M568
import SphereProofs.M585
import SphereProofs.M586
import SphereProofs.M587
import SphereProofs.M588
import SphereProofs.M590
import SphereProofs.M591
import SphereProofs.M608
import SphereProofs.M620
import SphereProofs.M627
import SphereProofs.M718
import SphereProofs.M726
import SphereProofs.M810
import SphereProofs.M884
import SphereProofs.M885
import SphereProofs.M901
import SphereProofs.M902
import SphereProofs.M903
import SphereProofs.M904
import SphereTasks.CubeDeficit

namespace Sphere.Tasks
open MeasureTheory

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev GoalM101 : Prop := M101
abbrev GoalM102 : Prop := M102
abbrev GoalM103 : Prop := M103
abbrev GoalM104 : Prop := M102 → M104
abbrev GoalM105 : Prop := M102 → M105
abbrev GoalM106 : Prop := M102 → M106
abbrev GoalM107 : Prop := M102 → M107
abbrev GoalM108 : Prop := M102 → M108
abbrev GoalM109 : Prop := M102 → M109
abbrev GoalM110 : Prop := M101 → M102 → M110
abbrev GoalM121 : Prop := M121
abbrev GoalM122 : Prop := M121 → M122
abbrev GoalM123 : Prop := M123
abbrev GoalM124 : Prop := M124
abbrev GoalM125 : Prop := M125
abbrev GoalM126 : Prop := M125 → M126
abbrev GoalM127 : Prop := M126 → M127
abbrev GoalM128 : Prop := M127 → M201 → M202 → M128
abbrev GoalM129 : Prop := M129
abbrev GoalM130 : Prop := M129 → M130
abbrev GoalM131 : Prop := M131
abbrev GoalM132 : Prop := M132
abbrev GoalM133 : Prop := M133
abbrev GoalM134 : Prop := M201 → M202 → M134
abbrev GoalM135 : Prop := M135
abbrev GoalM136 : Prop := M136
abbrev GoalM137 : Prop := M136 → M137
abbrev GoalM138 : Prop := M130 → M137 → M138
abbrev GoalM139 : Prop := M136 → M139
abbrev GoalM140 : Prop := M132 → M140
abbrev GoalM141 : Prop := M141
abbrev GoalM142 : Prop := M141 → M142
abbrev GoalM143 : Prop := M142 → M143
abbrev GoalM144 : Prop := M144
abbrev GoalM145 : Prop := M145
abbrev GoalM146 : Prop := M144 → M145 → M146
abbrev GoalM147 : Prop := M138 → M147
abbrev GoalM148 : Prop := M133 → M148
abbrev GoalM111 : Prop := M101 → M102 → M107 → M111
abbrev GoalM112 : Prop := M101 → M102 → M103 → M108 → M112
abbrev GoalM113 : Prop := M901 → M111 → M112 → M113
example : GoalM113 := @Sphere.Proofs.verifiedM113
abbrev GoalM170 : Prop := M170
abbrev GoalM178 : Prop := M170 → M178
abbrev GoalM171 : Prop := M170 → M178 → M171
abbrev GoalM172 : Prop := M170 → M178 → M171 → M172
abbrev GoalM173 : Prop := M170 → M153 → M173
abbrev GoalM174 : Prop := M174
abbrev GoalM175 : Prop := M175
abbrev GoalM176 : Prop := M175 → M176
abbrev GoalM177 : Prop := M170 → M173 → M174 → M176 → M177
example : GoalM177 := @Sphere.Proofs.verifiedM177
abbrev GoalM150 : Prop := M150
abbrev GoalM151 : Prop := M150 → M151
abbrev GoalM152 : Prop := M152
abbrev GoalM153 : Prop := M153
abbrev GoalM159 : Prop := M151 → M152 → M159
example : GoalM159 := @Sphere.Proofs.verifiedM159
abbrev GoalM179 : Prop := M179
abbrev GoalM180 : Prop := M170 → M171 → M178 → M179 → M180
abbrev GoalM181 : Prop := M170 → M181
abbrev GoalM182 : Prop := M170 → M182
abbrev GoalM183 : Prop := M170 → M178 → M183
abbrev GoalM184 : Prop := M170 → M172 → M184
abbrev GoalM185 : Prop := M158 → M177 → M185
abbrev GoalM186 : Prop := M154 → M155 → M156 → M157 → M169 → M180 → M181 → M182 → M183 → M184 → M185 → M186
example : GoalM186 := @Sphere.Proofs.verifiedM186
abbrev GoalM187 : Prop := M187
example : GoalM187 := @Sphere.Proofs.verifiedM187
abbrev GoalM188 : Prop := M150 → M186 → M187 → M188
example : GoalM188 := @Sphere.Proofs.verifiedM188
abbrev GoalM189 : Prop := M517 → M186 → M187 → M189
example : GoalM189 := @Sphere.Proofs.verifiedM189
abbrev GoalM190 : Prop := M517 → M190
abbrev GoalM191 : Prop := M517 → M153 → M191
abbrev GoalM192 : Prop := M153 → M192
abbrev GoalM160 : Prop := M160
abbrev GoalM161 : Prop := M161
abbrev GoalM162 : Prop := M162
abbrev GoalM163 : Prop := M163
abbrev GoalM164 : Prop := M164
abbrev GoalM165 : Prop := M165
abbrev GoalM166 : Prop := M166
abbrev GoalM167 : Prop := M167
abbrev GoalM168 : Prop := M168
abbrev GoalM169 : Prop := M160 → M161 → M162 → M163 → M164 → M165 → M166 → M167 → M168 → M169
example : GoalM169 := @Sphere.Proofs.verifiedM169
abbrev GoalM149 : Prop := M149
abbrev GoalM154 : Prop := M149 → M170 → M154
abbrev GoalM155 : Prop := M153 → M155
abbrev GoalM156 : Prop := M153 → M154 → M155 → M170 → M156
abbrev GoalM157 : Prop := M153 → M155 → M154 → M170 → M157
abbrev GoalM158 : Prop := M153 → M154 → M155 → M158
abbrev GoalM200 : Prop := M200
abbrev GoalM201 : Prop := M200 → M202 → M201
abbrev GoalM202 : Prop := M202
abbrev GoalM203 : Prop := M203
abbrev GoalM204 : Prop := M201 → M203 → M410 → M401 → M204
abbrev GoalM205 : Prop := M205
abbrev GoalM206 : Prop := M205 → M202 → M206
abbrev GoalM207 : Prop := M207
abbrev GoalM208 : Prop := M208
abbrev GoalM209 : Prop := M206 → M207 → M208 → M202 → M205 → M209
abbrev GoalM210 : Prop := M209 → M203 → M210
abbrev GoalM211 : Prop := M201 → M203 → M210 → M211
abbrev GoalM212 : Prop := M209 → M203 → M126 → M129 → M101 → M201 → M202 → M212
abbrev GoalM213 : Prop := M203 → M210 → M213
abbrev GoalM214 : Prop := M205 → M206 → M207 → M208 → M214
abbrev GoalM215 : Prop := M213 → M214 → M126 → M129 → M128 → M201 → M215
abbrev GoalM216 : Prop := M203 → M216
abbrev GoalM217 : Prop := M217
abbrev GoalM218 : Prop := M201 → M202 → M218
abbrev GoalM219 : Prop := M219
abbrev GoalM220 : Prop := M201 → M202 → M219 → M220
abbrev GoalM221 : Prop := M217 → M221
abbrev GoalM222 : Prop := M205 → M206 → M228 → M221 → M222
abbrev GoalM223 : Prop := M205 → M206 → M228 → M221 → M223
abbrev GoalM224 : Prop := M210 → M217 → M224
abbrev GoalM225 : Prop := M205 → M206 → M228 → M225
abbrev GoalM226 : Prop := M224 → M225 → M226
abbrev GoalM227 : Prop := M204 → M210 → M211 → M226 → M903 → M105 → M201 → M203 → M227
abbrev GoalM228 : Prop := M205 → M228
abbrev GoalM301 : Prop := M301
abbrev GoalM302 : Prop := M301 → M302
abbrev GoalM303 : Prop := M301 → M101 → M303
abbrev GoalM304 : Prop := M304
abbrev GoalM305 : Prop := M304 → M305
abbrev GoalM306 : Prop := M306
abbrev GoalM307 : Prop := M307
abbrev GoalM308 : Prop := M308
abbrev GoalM309 : Prop := M303 → M308 → M309
abbrev GoalM310 : Prop := M309 → M129 → M130 → M101 → M310
abbrev GoalM311 : Prop := M303 → M121 → M311
abbrev GoalM312 : Prop := M303 → M305 → M306 → M311 → M121 → M312
abbrev GoalM313 : Prop := M303 → M313
abbrev GoalM314 : Prop := M314
abbrev GoalM315 : Prop := M311 → M313 → M314 → M303 → M320 → M315
abbrev GoalM316 : Prop := M303 → M316
abbrev GoalM317 : Prop := M303 → M317
abbrev GoalM318 : Prop := M315 → M316 → M317 → M318
abbrev GoalM319 : Prop := M303 → M319
abbrev GoalM320 : Prop := M320
abbrev GoalM321 : Prop := M302 → M303 → M320 → M321
abbrev GoalM322 : Prop := M309 → M310 → M320 → M129 → M322
abbrev GoalM323 : Prop := M322 → M101 → M301 → M323
abbrev GoalM324 : Prop := M321 → M302 → M320 → M324
abbrev GoalM325 : Prop := M320 → M322 → M323 → M324 → M146 → M310 → M325
abbrev GoalM326 : Prop := M326
abbrev GoalM327 : Prop := M306 → M327
abbrev GoalM328 : Prop := M304 → M305 → M328
abbrev GoalM329 : Prop := M329
abbrev GoalM330 : Prop := M329 → M330
abbrev GoalM331 : Prop := M331
abbrev GoalM332 : Prop := M332
abbrev GoalM333 : Prop := M326 → M327 → M328 → M330 → M331 → M332 → M333
abbrev GoalM334 : Prop := M301 → M334
abbrev GoalM335 : Prop := M334 → M301 → M335
abbrev GoalM336 : Prop := M307 → M335 → M336
abbrev GoalM337 : Prop := M307 → M337
abbrev GoalM338 : Prop := M307 → M338
abbrev GoalM339 : Prop := M334 → M335 → M337 → M338 → M339
abbrev GoalM340 : Prop := M307 → M335 → M340
abbrev GoalM341 : Prop := M336 → M337 → M338 → M339 → M340 → M341
abbrev GoalM342 : Prop := M336 → M337 → M338 → M339 → M340 → M342
abbrev GoalM343 : Prop := M307 → M343
abbrev GoalM344 : Prop := M343 → M307 → M344
abbrev GoalM345 : Prop := M343 → M344 → M336 → M338 → M345
abbrev GoalM346 : Prop := M336 → M338 → M307 → M346
abbrev GoalM347 : Prop := M332 → M334 → M335 → M341 → M342 → M345 → M346 → M347
abbrev GoalM348 : Prop := M102 → M348
abbrev GoalM349 : Prop := M347 → M348 → M122 → M349
abbrev GoalM350 : Prop := M350
abbrev GoalM351 : Prop := M351
abbrev GoalM352 : Prop := M307 → M352
abbrev GoalM353 : Prop := M353
abbrev GoalM354 : Prop := M353 → M354
abbrev GoalM355 : Prop := M307 → M355
abbrev GoalM356 : Prop := M350 → M351 → M352 → M354 → M355 → M122 → M356
abbrev GoalM401 : Prop := M201 → M202 → M401
abbrev GoalM402 : Prop := M401 → M126 → M402
abbrev GoalM403 : Prop := M403
abbrev GoalM404 : Prop := M404
abbrev GoalM405 : Prop := M405
abbrev GoalM406 : Prop := M406
abbrev GoalM407 : Prop := M407
abbrev GoalM408 : Prop := M121 → M122 → M408
abbrev GoalM409 : Prop := M405 → M407 → M408 → M121 → M122 → M409
abbrev GoalM410 : Prop := M401 → M402 → M405 → M409 → M410
abbrev GoalM411 : Prop := M410 → M126 → M202 → M201 → M411
abbrev GoalM412 : Prop := M408 → M405 → M121 → M122 → M412
abbrev GoalM413 : Prop := M413
abbrev GoalM414 : Prop := M405 → M414
abbrev GoalM415 : Prop := M412 → M413 → M414 → M201 → M122 → M405 → M415
abbrev GoalM416 : Prop := M405 → M416
abbrev GoalM417 : Prop := M304 → M121 → M417
abbrev GoalM418 : Prop := M121 → M418
abbrev GoalM419 : Prop := M417 → M418 → M419
abbrev GoalM420 : Prop := M418 → M419 → M420
abbrev GoalM421 : Prop := M416 → M417 → M418 → M420 → M326 → M333 → M122 → M421
abbrev GoalM422 : Prop := M422
abbrev GoalM423 : Prop := M405 → M416 → M421 → M422 → M121 → M122 → M423
abbrev GoalM424 : Prop := M416 → M423 → M424
abbrev GoalM425 : Prop := M420 → M421 → M422 → M416 → M122 → M425
abbrev GoalM426 : Prop := M348 → M402 → M405 → M416 → M423 → M426
abbrev GoalM427 : Prop := M405 → M427
abbrev GoalM428 : Prop := M405 → M428
abbrev GoalM429 : Prop := M429
abbrev GoalM430 : Prop := M430
abbrev GoalM431 : Prop := M405 → M431
abbrev GoalM432 : Prop := M432
abbrev GoalM433 : Prop := M407 → M433
abbrev GoalM434 : Prop := M433 → M407 → M201 → M434
abbrev GoalM435 : Prop := M407 → M435
abbrev GoalM436 : Prop := M436
abbrev GoalM437 : Prop := M435 → M436 → M427 → M405 → M402 → M121 → M122 → M437
abbrev GoalM438 : Prop := M407 → M438
abbrev GoalM439 : Prop := M439
abbrev GoalM440 : Prop := M438 → M439 → M427 → M437 → M411 → M402 → M405 → M440
abbrev GoalM441 : Prop := M410 → M441
abbrev GoalM442 : Prop := M441 → M434 → M202 → M201 → M442
abbrev GoalM443 : Prop := M441 → M437 → M443
abbrev GoalM444 : Prop := M406 → M201 → M202 → M444
abbrev GoalM445 : Prop := M443 → M444 → M410 → M202 → M201 → M445
abbrev GoalM446 : Prop := M405 → M406 → M201 → M202 → M446
abbrev GoalM447 : Prop := M445 → M446 → M405 → M102 → M447
abbrev GoalM448 : Prop := M405 → M121 → M122 → M448
abbrev GoalM449 : Prop := M401 → M449
abbrev GoalM450 : Prop := M202 → M201 → M450
abbrev GoalM451 : Prop := M451
abbrev GoalM452 : Prop := M443 → M444 → M448 → M449 → M450 → M451 → M402 → M401 → M442 → M452
abbrev GoalM453 : Prop := M125 → M453
abbrev GoalM454 : Prop := M454
abbrev GoalM455 : Prop := M455
abbrev GoalM456 : Prop := M455 → M456
abbrev GoalM457 : Prop := M453 → M454 → M456 → M125 → M457
abbrev GoalM458 : Prop := M437 → M201 → M202 → M458
abbrev GoalM459 : Prop := M406 → M205 → M459
abbrev GoalM460 : Prop := M458 → M459 → M444 → M446 → M201 → M460
abbrev GoalM461 : Prop := M411 → M461
abbrev GoalM462 : Prop := M434 → M437 → M440 → M102 → M462
abbrev GoalM463 : Prop := M457 → M126 → M202 → M437 → M201 → M463
abbrev GoalM464 : Prop := M434 → M437 → M440 → M464
abbrev GoalM465 : Prop := M458 → M437 → M465
abbrev GoalM466 : Prop := M442 → M443 → M447 → M452 → M461 → M462 → M463 → M464 → M465 → M466
abbrev GoalM501 : Prop := M101 → M102 → M110 → M130 → M501
abbrev GoalM502 : Prop := M125 → M502
abbrev GoalM503 : Prop := M129 → M130 → M503
abbrev GoalM504 : Prop := M501 → M502 → M126 → M204 → M203 → M128 → M504
abbrev GoalM505 : Prop := M501 → M504 → M128 → M129 → M201 → M505
abbrev GoalM506 : Prop := M501 → M502 → M125 → M129 → M204 → M203 → M128 → M506
abbrev GoalM507 : Prop := M507
abbrev GoalM508 : Prop := M508
abbrev GoalM509 : Prop := M509
abbrev GoalM510 : Prop := M510
abbrev GoalM511 : Prop := M508 → M510 → M511
abbrev GoalM512 : Prop := M508 → M511 → M512
abbrev GoalM513 : Prop := M513
abbrev GoalM514 : Prop := M508 → M513 → M514
abbrev GoalM515 : Prop := M125 → M515
abbrev GoalM516 : Prop := M515 → M516
abbrev GoalM517 : Prop := M101 → M517
abbrev GoalM518 : Prop := M101 → M517 → M586 → M587 → M588 → M518
example : GoalM518 := @Sphere.Proofs.verifiedM518
abbrev GoalM519 : Prop := M101 → M589 → M590 → M591 → M519
example : GoalM519 := @Sphere.Proofs.verifiedM519
abbrev GoalM520 : Prop := M517 → M130 → M146 → M520
abbrev GoalM521 : Prop := M517 → M125 → M521
abbrev GoalM522 : Prop := M518 → M520 → M521 → M522
abbrev GoalM523 : Prop := M517 → M523
abbrev GoalM524 : Prop := M523 → M524
abbrev GoalM525 : Prop := M525
abbrev GoalM526 : Prop := M522 → M523 → M524 → M525 → M526
abbrev GoalM527 : Prop := M522 → M523 → M525 → M527
abbrev GoalM528 : Prop := M507 → M509 → M512 → M518 → M520 → M521 → M523 → M524 → M525 → M526 → M527 → M528
abbrev GoalM529 : Prop := M501 → M507 → M509 → M512 → M521 → M523 → M524 → M526 → M527 → M529
abbrev GoalM530 : Prop := M526 → M529 → M523 → M530
abbrev GoalM531 : Prop := M527 → M529 → M531
abbrev GoalM532 : Prop := M109 → M505 → M523 → M530 → M532
abbrev GoalM533 : Prop := M107 → M505 → M523 → M531 → M533
abbrev GoalM534 : Prop := M130 → M146 → M519 → M534
abbrev GoalM535 : Prop := M125 → M534 → M535
abbrev GoalM536 : Prop := M535 → M536
abbrev GoalM537 : Prop := M519 → M534 → M535 → M537
abbrev GoalM538 : Prop := M537 → M538
abbrev GoalM539 : Prop := M535 → M536 → M537 → M538 → M539
abbrev GoalM540 : Prop := M536 → M538 → M540
abbrev GoalM541 : Prop := M519 → M534 → M535 → M537 → M538 → M539 → M540 → M541
abbrev GoalM542 : Prop := M534 → M535 → M536 → M538 → M539 → M540 → M541 → M542
abbrev GoalM543 : Prop := M501 → M507 → M509 → M512 → M534 → M538 → M539 → M542 → M543
abbrev GoalM544 : Prop := M501 → M507 → M509 → M512 → M534 → M538 → M541 → M542 → M544
abbrev GoalM545 : Prop := M507 → M534 → M535 → M537 → M545
abbrev GoalM546 : Prop := M536 → M546
abbrev GoalM547 : Prop := M535 → M547
abbrev GoalM548 : Prop := M548
abbrev GoalM549 : Prop := M507 → M509 → M512 → M519 → M534 → M535 → M536 → M537 → M546 → M547 → M548 → M549
abbrev GoalM550 : Prop := M538 → M550
abbrev GoalM551 : Prop := M534 → M551
abbrev GoalM552 : Prop := M109 → M505 → M507 → M536 → M539 → M543 → M551 → M552
abbrev GoalM553 : Prop := M108 → M505 → M507 → M536 → M539 → M543 → M550 → M553
abbrev GoalM554 : Prop := M108 → M505 → M507 → M536 → M539 → M543 → M550 → M554
abbrev GoalM555 : Prop := M107 → M505 → M507 → M541 → M544 → M550 → M555
abbrev GoalM556 : Prop := M205 → M446 → M556
abbrev GoalM557 : Prop := M592 → M593 → M594 → M595 → M557
example : GoalM557 := @Sphere.Proofs.verifiedM557
abbrev GoalM558 : Prop := M519 → M557 → M558
abbrev GoalM559 : Prop := M125 → M558 → M559
abbrev GoalM560 : Prop := M201 → M556 → M558 → M559 → M560
abbrev GoalM561 : Prop := M124 → M202 → M561
abbrev GoalM562 : Prop := M125 → M562
abbrev GoalM563 : Prop := M121 → M122 → M333 → M422 → M561 → M563
abbrev GoalM564 : Prop := M332 → M422 → M204 → M501 → M514 → M561 → M562 → M563 → M201 → M564
abbrev GoalM565 : Prop := M556 → M564 → M565
abbrev GoalM566 : Prop := M310 → M320 → M322 → M325 → M507 → M509 → M512 → M566
abbrev GoalM567 : Prop := M122 → M124 → M309 → M320 → M501 → M514 → M566 → M567
abbrev GoalM568 : Prop := M108 → M505 → M567 → M568
example : GoalM568 := @Sphere.Proofs.verifiedM568
abbrev GoalM569 : Prop := M121 → M122 → M124 → M347 → M351 → M569
abbrev GoalM570 : Prop := M122 → M570
abbrev GoalM571 : Prop := M569 → M570 → M571
abbrev GoalM572 : Prop := M129 → M572
abbrev GoalM573 : Prop := M122 → M569 → M570 → M571 → M572 → M573
abbrev GoalM574 : Prop := M356 → M569 → M572 → M573 → M574
abbrev GoalM575 : Prop := M353 → M569 → M573 → M574 → M575
abbrev GoalM576 : Prop := M572 → M575 → M576
abbrev GoalM577 : Prop := M124 → M351 → M575 → M576 → M577
abbrev GoalM578 : Prop := M351 → M356 → M569 → M576 → M577 → M578
abbrev GoalM579 : Prop := M122 → M351 → M578 → M579
abbrev GoalM580 : Prop := M351 → M572 → M576 → M580
abbrev GoalM581 : Prop := M125 → M576 → M577 → M580 → M581
abbrev GoalM582 : Prop := M501 → M507 → M512 → M578 → M580 → M581 → M583 → M582
abbrev GoalM583 : Prop := M351 → M501 → M583
abbrev GoalM584 : Prop := M122 → M124 → M501 → M514 → M582 → M583 → M584
abbrev GoalM585 : Prop := M108 → M505 → M584 → M585
example : GoalM585 := @Sphere.Proofs.verifiedM585
abbrev GoalM586 : Prop := M159 → M189 → M586
example : GoalM586 := @Sphere.Proofs.verifiedM586
abbrev GoalM587 : Prop := M159 → M189 → M587
example : GoalM587 := @Sphere.Proofs.verifiedM587
abbrev GoalM588 : Prop := M517 → M190 → M191 → M588
example : GoalM588 := @Sphere.Proofs.verifiedM588
abbrev GoalM589 : Prop := M589
abbrev GoalM590 : Prop := M159 → M188 → M590
example : GoalM590 := @Sphere.Proofs.verifiedM590
abbrev GoalM591 : Prop := M159 → M188 → M192 → M591
example : GoalM591 := @Sphere.Proofs.verifiedM591
abbrev GoalM592 : Prop := M592
abbrev GoalM593 : Prop := M593
abbrev GoalM594 : Prop := M594
abbrev GoalM595 : Prop := M594 → M101 → M595
abbrev GoalM601 : Prop := M601
abbrev GoalM602 : Prop := M601 → M602
abbrev GoalM603 : Prop := M601 → M603
abbrev GoalM604 : Prop := M601 → M604
abbrev GoalM605 : Prop := M601 → M605
abbrev GoalM606 : Prop := M603 → M604 → M605 → M606
abbrev GoalM607 : Prop := M106 → M606 → M211 → M607
abbrev GoalM608 : Prop := M636 → M637 → M638 → M608
example : GoalM608 := @Sphere.Proofs.verifiedM608
abbrev GoalM609 : Prop := M608 → M125 → M130 → M609
abbrev GoalM610 : Prop := M125 → M129 → M130 → M610
abbrev GoalM611 : Prop := M611
abbrev GoalM612 : Prop := M610 → M611 → M130 → M612
abbrev GoalM613 : Prop := M610 → M612 → M613
abbrev GoalM614 : Prop := M610 → M612 → M614
abbrev GoalM615 : Prop := M613 → M615
abbrev GoalM616 : Prop := M606 → M610 → M612 → M613 → M616
abbrev GoalM617 : Prop := M606 → M611 → M612 → M613 → M614 → M616 → M617
abbrev GoalM618 : Prop := M615 → M617 → M503 → M606 → M612 → M610 → M618
abbrev GoalM619 : Prop := M617 → M618 → M212 → M128 → M203 → M201 → M211 → M619
abbrev GoalM620 : Prop := M619 → M505 → M107 → M620
example : GoalM620 := @Sphere.Proofs.verifiedM620
abbrev GoalM621 : Prop := M610 → M616 → M621
abbrev GoalM622 : Prop := M610 → M612 → M614 → M615 → M621 → M622
abbrev GoalM623 : Prop := M610 → M621 → M615 → M622 → M613 → M612 → M623
abbrev GoalM624 : Prop := M606 → M610 → M613 → M621 → M624
abbrev GoalM625 : Prop := M611 → M615 → M621 → M622 → M623 → M624 → M610 → M612 → M613 → M625
abbrev GoalM626 : Prop := M625 → M212 → M503 → M128 → M203 → M201 → M211 → M626
abbrev GoalM627 : Prop := M626 → M505 → M103 → M627
example : GoalM627 := @Sphere.Proofs.verifiedM627
abbrev GoalM628 : Prop := M628
abbrev GoalM629 : Prop := M628 → M716 → M444 → M320 → M401 → M629
abbrev GoalM630 : Prop := M630
abbrev GoalM631 : Prop := M631
abbrev GoalM632 : Prop := M628 → M629 → M630 → M631 → M632
abbrev GoalM633 : Prop := M602 → M633
abbrev GoalM634 : Prop := M633 → M634
abbrev GoalM635 : Prop := M628 → M629 → M630 → M631 → M634 → M212 → M506 → M203 → M635
abbrev GoalM636 : Prop := M636
abbrev GoalM637 : Prop := M637
abbrev GoalM638 : Prop := M638
abbrev GoalM701 : Prop := M701
abbrev GoalM702 : Prop := M410 → M437 → M466 → M702
abbrev GoalM703 : Prop := M701 → M703
abbrev GoalM704 : Prop := M702 → M703 → M121 → M122 → M402 → M416 → M704
abbrev GoalM705 : Prop := M705
abbrev GoalM706 : Prop := M701 → M202 → M201 → M706
abbrev GoalM707 : Prop := M701 → M705 → M401 → M707
abbrev GoalM708 : Prop := M706 → M707 → M708
abbrev GoalM709 : Prop := M704 → M708 → M126 → M709
abbrev GoalM710 : Prop := M710
abbrev GoalM711 : Prop := M711
abbrev GoalM712 : Prop := M320 → M711 → M430 → M432 → M712
abbrev GoalM713 : Prop := M711 → M713
abbrev GoalM714 : Prop := M711 → M714
abbrev GoalM715 : Prop := M715
abbrev GoalM716 : Prop := M710 → M711 → M712 → M713 → M714 → M715 → M716
abbrev GoalM717 : Prop := M716 → M320 → M717
abbrev GoalM718 : Prop := M717 → M401 → M718
example : GoalM718 := @Sphere.Proofs.verifiedM718
abbrev GoalM719 : Prop := M126 → M415 → M426 → M211 → M719
abbrev GoalM720 : Prop := M415 → M720
abbrev GoalM721 : Prop := M202 → M401 → M201 → M721
abbrev GoalM722 : Prop := M722
abbrev GoalM723 : Prop := M428 → M429 → M430 → M431 → M432 → M723
abbrev GoalM724 : Prop := M719 → M720 → M721 → M722 → M723 → M724
abbrev GoalM725 : Prop := M725
abbrev GoalM726 : Prop := M724 → M725 → M726
example : GoalM726 := @Sphere.Proofs.verifiedM726
abbrev GoalM727 : Prop := M411 → M415 → M727
abbrev GoalM728 : Prop := M427 → M728
abbrev GoalM729 : Prop := M428 → M429 → M430 → M431 → M432 → M729
abbrev GoalM730 : Prop := M428 → M429 → M430 → M431 → M730
abbrev GoalM731 : Prop := M731
abbrev GoalM732 : Prop := M202 → M401 → M201 → M732
abbrev GoalM733 : Prop := M202 → M401 → M201 → M733
abbrev GoalM734 : Prop := M416 → M423 → M426 → M428 → M734
abbrev GoalM735 : Prop := M719 → M727 → M728 → M729 → M730 → M731 → M732 → M733 → M734 → M402 → M428 → M735
abbrev GoalM736 : Prop := M735 → M736
abbrev GoalM801 : Prop := M201 → M202 → M801
abbrev GoalM802 : Prop := M801 → M126 → M201 → M202 → M802
abbrev GoalM803 : Prop := M121 → M122 → M407 → M803
abbrev GoalM804 : Prop := M101 → M804
abbrev GoalM805 : Prop := M101 → M805
abbrev GoalM806 : Prop := M806
abbrev GoalM807 : Prop := M804 → M805 → M806 → M202 → M829 → M807
abbrev GoalM808 : Prop := M808
abbrev GoalM809 : Prop := M809
abbrev GoalM810 : Prop := M810
example : GoalM810 := @Sphere.Proofs.verifiedM810
abbrev GoalM811 : Prop := M101 → M320 → M811
abbrev GoalM812 : Prop := M811 → M812
abbrev GoalM813 : Prop := M811 → M813
abbrev GoalM814 : Prop := M811 → M812 → M813 → M403 → M121 → M122 → M814
abbrev GoalM815 : Prop := M320 → M811 → M814 → M513 → M514 → M110 → M201 → M202 → M815
abbrev GoalM816 : Prop := M201 → M202 → M816
abbrev GoalM817 : Prop := M817
abbrev GoalM818 : Prop := M125 → M446 → M201 → M202 → M818
abbrev GoalM819 : Prop := M818 → M130 → M446 → M201 → M819
abbrev GoalM820 : Prop := M121 → M820
abbrev GoalM821 : Prop := M701 → M821
abbrev GoalM822 : Prop := M821 → M822
abbrev GoalM823 : Prop := M821 → M822 → M823
abbrev GoalM824 : Prop := M821 → M822 → M823 → M201 → M202 → M701 → M403 → M824
abbrev GoalM825 : Prop := M821 → M822 → M823 → M202 → M201 → M701 → M403 → M825
abbrev GoalM826 : Prop := M826
abbrev GoalM827 : Prop := M701 → M827
abbrev GoalM828 : Prop := M827 → M351 → M122 → M828
abbrev GoalM851 : Prop := M851
abbrev GoalM852 : Prop := M125 → M129 → M130 → M852
abbrev GoalM853 : Prop := M853
abbrev GoalM854 : Prop := M852 → M130 → M854
abbrev GoalM855 : Prop := M855
abbrev GoalM856 : Prop := M852 → M854 → M855 → M856
abbrev GoalM857 : Prop := M634 → M852 → M855 → M856 → M857
abbrev GoalM858 : Prop := M852 → M854 → M855 → M856 → M858
abbrev GoalM859 : Prop := M855 → M859
abbrev GoalM860 : Prop := M856 → M857 → M858 → M859 → M852 → M855 → M860
abbrev GoalM861 : Prop := M852 → M855 → M861
abbrev GoalM862 : Prop := M854 → M855 → M862
abbrev GoalM863 : Prop := M634 → M855 → M857 → M862 → M633 → M854 → M863
abbrev GoalM864 : Prop := M862 → M863 → M855 → M854 → M864
abbrev GoalM865 : Prop := M129 → M865
abbrev GoalM866 : Prop := M855 → M857 → M858 → M860 → M861 → M863 → M864 → M865 → M866
abbrev GoalM867 : Prop := M851 → M852 → M854 → M857 → M866 → M867
abbrev GoalM868 : Prop := M868
abbrev GoalM869 : Prop := M868 → M869
abbrev GoalM870 : Prop := M868 → M869 → M870
abbrev GoalM871 : Prop := M871
abbrev GoalM872 : Prop := M602 → M871 → M122 → M872
abbrev GoalM873 : Prop := M871 → M872 → M873
abbrev GoalM874 : Prop := M871 → M872 → M874
abbrev GoalM875 : Prop := M871 → M872 → M873 → M875
abbrev GoalM876 : Prop := M874 → M875 → M876
abbrev GoalM881 : Prop := M881
abbrev GoalM882 : Prop := M882
abbrev GoalM883 : Prop := M883
abbrev GoalM884 : Prop := M884
example : GoalM884 := @Sphere.Proofs.verifiedM884
abbrev GoalM885 : Prop := M884 → M885
example : GoalM885 := @Sphere.Proofs.verifiedM885
abbrev GoalM829 : Prop := M201 → M202 → M829
abbrev GoalM830 : Prop := M811 → M814 → M830
abbrev GoalM901 : Prop := M103 → M106 → M107 → M108 → M109 → M532 → M533 → M552 → M553 → M554 → M555 → M568 → M585 → M607 → M620 → M627 → M901
example : GoalM901 := @Sphere.Proofs.verifiedM901
abbrev GoalM902 : Prop := M718 → M726 → M736 → M902
example : GoalM902 := @Sphere.Proofs.verifiedM902
abbrev GoalM903 : Prop := M901 → M902 → M466 → M709 → M104 → M105 → M103 → M903
example : GoalM903 := @Sphere.Proofs.verifiedM903
abbrev GoalM904 : Prop := M901 → M903 → M105 → M904
example : GoalM904 := @Sphere.Proofs.verifiedM904

structure Core : Prop where
  m101 : GoalM101
  m102 : GoalM102
  m103 : GoalM103
  m104 : GoalM104
  m105 : GoalM105
  m106 : GoalM106
  m107 : GoalM107
  m108 : GoalM108
  m109 : GoalM109
  m110 : GoalM110
  m121 : GoalM121
  m122 : GoalM122
  m124 : GoalM124
  m125 : GoalM125
  m126 : GoalM126
  m127 : GoalM127
  m128 : GoalM128
  m129 : GoalM129
  m130 : GoalM130
  m144 : GoalM144
  m145 : GoalM145
  m146 : GoalM146
  m170 : GoalM170
  m178 : GoalM178
  m171 : GoalM171
  m172 : GoalM172
  m173 : GoalM173
  m174 : GoalM174
  m175 : GoalM175
  m176 : GoalM176
  m150 : GoalM150
  m151 : GoalM151
  m152 : GoalM152
  m153 : GoalM153
  m179 : GoalM179
  m180 : GoalM180
  m181 : GoalM181
  m182 : GoalM182
  m183 : GoalM183
  m184 : GoalM184
  m185 : GoalM185
  m190 : GoalM190
  m191 : GoalM191
  m192 : GoalM192
  m160 : GoalM160
  m161 : GoalM161
  m162 : GoalM162
  m163 : GoalM163
  m164 : GoalM164
  m165 : GoalM165
  m166 : GoalM166
  m167 : GoalM167
  m168 : GoalM168
  m149 : GoalM149
  m154 : GoalM154
  m155 : GoalM155
  m156 : GoalM156
  m157 : GoalM157
  m158 : GoalM158
  m200 : GoalM200
  m201 : GoalM201
  m202 : GoalM202
  m203 : GoalM203
  m204 : GoalM204
  m205 : GoalM205
  m206 : GoalM206
  m207 : GoalM207
  m208 : GoalM208
  m209 : GoalM209
  m210 : GoalM210
  m211 : GoalM211
  m212 : GoalM212
  m301 : GoalM301
  m302 : GoalM302
  m303 : GoalM303
  m304 : GoalM304
  m305 : GoalM305
  m306 : GoalM306
  m307 : GoalM307
  m308 : GoalM308
  m309 : GoalM309
  m310 : GoalM310
  m320 : GoalM320
  m321 : GoalM321
  m322 : GoalM322
  m323 : GoalM323
  m324 : GoalM324
  m325 : GoalM325
  m326 : GoalM326
  m327 : GoalM327
  m328 : GoalM328
  m329 : GoalM329
  m330 : GoalM330
  m331 : GoalM331
  m332 : GoalM332
  m333 : GoalM333
  m334 : GoalM334
  m335 : GoalM335
  m336 : GoalM336
  m337 : GoalM337
  m338 : GoalM338
  m339 : GoalM339
  m340 : GoalM340
  m341 : GoalM341
  m342 : GoalM342
  m343 : GoalM343
  m344 : GoalM344
  m345 : GoalM345
  m346 : GoalM346
  m347 : GoalM347
  m348 : GoalM348
  m350 : GoalM350
  m351 : GoalM351
  m352 : GoalM352
  m353 : GoalM353
  m354 : GoalM354
  m355 : GoalM355
  m356 : GoalM356
  m401 : GoalM401
  m402 : GoalM402
  m405 : GoalM405
  m406 : GoalM406
  m407 : GoalM407
  m408 : GoalM408
  m409 : GoalM409
  m410 : GoalM410
  m411 : GoalM411
  m412 : GoalM412
  m413 : GoalM413
  m414 : GoalM414
  m415 : GoalM415
  m416 : GoalM416
  m417 : GoalM417
  m418 : GoalM418
  m419 : GoalM419
  m420 : GoalM420
  m421 : GoalM421
  m422 : GoalM422
  m423 : GoalM423
  m426 : GoalM426
  m427 : GoalM427
  m428 : GoalM428
  m429 : GoalM429
  m430 : GoalM430
  m431 : GoalM431
  m432 : GoalM432
  m433 : GoalM433
  m434 : GoalM434
  m435 : GoalM435
  m436 : GoalM436
  m437 : GoalM437
  m438 : GoalM438
  m439 : GoalM439
  m440 : GoalM440
  m441 : GoalM441
  m442 : GoalM442
  m443 : GoalM443
  m444 : GoalM444
  m445 : GoalM445
  m446 : GoalM446
  m447 : GoalM447
  m448 : GoalM448
  m449 : GoalM449
  m450 : GoalM450
  m451 : GoalM451
  m452 : GoalM452
  m453 : GoalM453
  m454 : GoalM454
  m455 : GoalM455
  m456 : GoalM456
  m457 : GoalM457
  m458 : GoalM458
  m461 : GoalM461
  m462 : GoalM462
  m463 : GoalM463
  m464 : GoalM464
  m465 : GoalM465
  m466 : GoalM466
  m501 : GoalM501
  m502 : GoalM502
  m503 : GoalM503
  m504 : GoalM504
  m505 : GoalM505
  m507 : GoalM507
  m508 : GoalM508
  m509 : GoalM509
  m510 : GoalM510
  m511 : GoalM511
  m512 : GoalM512
  m513 : GoalM513
  m514 : GoalM514
  m517 : GoalM517
  m520 : GoalM520
  m521 : GoalM521
  m522 : GoalM522
  m523 : GoalM523
  m524 : GoalM524
  m525 : GoalM525
  m526 : GoalM526
  m527 : GoalM527
  m529 : GoalM529
  m530 : GoalM530
  m531 : GoalM531
  m532 : GoalM532
  m533 : GoalM533
  m534 : GoalM534
  m535 : GoalM535
  m536 : GoalM536
  m537 : GoalM537
  m538 : GoalM538
  m539 : GoalM539
  m540 : GoalM540
  m541 : GoalM541
  m542 : GoalM542
  m543 : GoalM543
  m544 : GoalM544
  m550 : GoalM550
  m551 : GoalM551
  m552 : GoalM552
  m553 : GoalM553
  m554 : GoalM554
  m555 : GoalM555
  m566 : GoalM566
  m567 : GoalM567
  m569 : GoalM569
  m570 : GoalM570
  m571 : GoalM571
  m572 : GoalM572
  m573 : GoalM573
  m574 : GoalM574
  m575 : GoalM575
  m576 : GoalM576
  m577 : GoalM577
  m578 : GoalM578
  m580 : GoalM580
  m581 : GoalM581
  m582 : GoalM582
  m583 : GoalM583
  m584 : GoalM584
  m589 : GoalM589
  m601 : GoalM601
  m603 : GoalM603
  m604 : GoalM604
  m605 : GoalM605
  m606 : GoalM606
  m607 : GoalM607
  m610 : GoalM610
  m611 : GoalM611
  m612 : GoalM612
  m613 : GoalM613
  m614 : GoalM614
  m615 : GoalM615
  m616 : GoalM616
  m617 : GoalM617
  m618 : GoalM618
  m619 : GoalM619
  m621 : GoalM621
  m622 : GoalM622
  m623 : GoalM623
  m624 : GoalM624
  m625 : GoalM625
  m626 : GoalM626
  m701 : GoalM701
  m702 : GoalM702
  m703 : GoalM703
  m704 : GoalM704
  m705 : GoalM705
  m706 : GoalM706
  m707 : GoalM707
  m708 : GoalM708
  m709 : GoalM709
  m710 : GoalM710
  m711 : GoalM711
  m712 : GoalM712
  m713 : GoalM713
  m714 : GoalM714
  m715 : GoalM715
  m716 : GoalM716
  m717 : GoalM717
  m719 : GoalM719
  m720 : GoalM720
  m721 : GoalM721
  m722 : GoalM722
  m723 : GoalM723
  m724 : GoalM724
  m725 : GoalM725
  m727 : GoalM727
  m728 : GoalM728
  m729 : GoalM729
  m730 : GoalM730
  m731 : GoalM731
  m732 : GoalM732
  m733 : GoalM733
  m734 : GoalM734
  m735 : GoalM735
  m736 : GoalM736

structure Portfolio : Prop where
  core : Core
  m123 : GoalM123
  m131 : GoalM131
  m132 : GoalM132
  m133 : GoalM133
  m134 : GoalM134
  m135 : GoalM135
  m136 : GoalM136
  m137 : GoalM137
  m138 : GoalM138
  m139 : GoalM139
  m140 : GoalM140
  m141 : GoalM141
  m142 : GoalM142
  m143 : GoalM143
  m147 : GoalM147
  m148 : GoalM148
  m111 : GoalM111
  m112 : GoalM112
  m213 : GoalM213
  m214 : GoalM214
  m215 : GoalM215
  m216 : GoalM216
  m217 : GoalM217
  m218 : GoalM218
  m219 : GoalM219
  m220 : GoalM220
  m221 : GoalM221
  m222 : GoalM222
  m223 : GoalM223
  m224 : GoalM224
  m225 : GoalM225
  m226 : GoalM226
  m227 : GoalM227
  m228 : GoalM228
  m311 : GoalM311
  m312 : GoalM312
  m313 : GoalM313
  m314 : GoalM314
  m315 : GoalM315
  m316 : GoalM316
  m317 : GoalM317
  m318 : GoalM318
  m319 : GoalM319
  m349 : GoalM349
  m403 : GoalM403
  m404 : GoalM404
  m424 : GoalM424
  m425 : GoalM425
  m459 : GoalM459
  m460 : GoalM460
  m506 : GoalM506
  m515 : GoalM515
  m516 : GoalM516
  m528 : GoalM528
  m545 : GoalM545
  m546 : GoalM546
  m547 : GoalM547
  m548 : GoalM548
  m549 : GoalM549
  m556 : GoalM556
  m558 : GoalM558
  m559 : GoalM559
  m560 : GoalM560
  m561 : GoalM561
  m562 : GoalM562
  m563 : GoalM563
  m564 : GoalM564
  m565 : GoalM565
  m579 : GoalM579
  m592 : GoalM592
  m593 : GoalM593
  m594 : GoalM594
  m595 : GoalM595
  m602 : GoalM602
  m609 : GoalM609
  m628 : GoalM628
  m629 : GoalM629
  m630 : GoalM630
  m631 : GoalM631
  m632 : GoalM632
  m633 : GoalM633
  m634 : GoalM634
  m635 : GoalM635
  m636 : GoalM636
  m637 : GoalM637
  m638 : GoalM638
  m801 : GoalM801
  m802 : GoalM802
  m803 : GoalM803
  m804 : GoalM804
  m805 : GoalM805
  m806 : GoalM806
  m807 : GoalM807
  m808 : GoalM808
  m809 : GoalM809
  m811 : GoalM811
  m812 : GoalM812
  m813 : GoalM813
  m814 : GoalM814
  m815 : GoalM815
  m816 : GoalM816
  m817 : GoalM817
  m818 : GoalM818
  m819 : GoalM819
  m820 : GoalM820
  m821 : GoalM821
  m822 : GoalM822
  m823 : GoalM823
  m824 : GoalM824
  m825 : GoalM825
  m826 : GoalM826
  m827 : GoalM827
  m828 : GoalM828
  m851 : GoalM851
  m852 : GoalM852
  m853 : GoalM853
  m854 : GoalM854
  m855 : GoalM855
  m856 : GoalM856
  m857 : GoalM857
  m858 : GoalM858
  m859 : GoalM859
  m860 : GoalM860
  m861 : GoalM861
  m862 : GoalM862
  m863 : GoalM863
  m864 : GoalM864
  m865 : GoalM865
  m866 : GoalM866
  m867 : GoalM867
  m868 : GoalM868
  m869 : GoalM869
  m870 : GoalM870
  m871 : GoalM871
  m872 : GoalM872
  m873 : GoalM873
  m874 : GoalM874
  m875 : GoalM875
  m876 : GoalM876
  m881 : GoalM881
  m882 : GoalM882
  m883 : GoalM883
  m829 : GoalM829
  m830 : GoalM830

theorem buildM103 (p : Core) : M103 :=
  p.m103
theorem buildM102 (p : Core) : M102 :=
  p.m102
theorem buildM106 (p : Core) : M106 :=
  p.m106 (buildM102 p)
theorem buildM107 (p : Core) : M107 :=
  p.m107 (buildM102 p)
theorem buildM108 (p : Core) : M108 :=
  p.m108 (buildM102 p)
theorem buildM109 (p : Core) : M109 :=
  p.m109 (buildM102 p)
theorem buildM101 (p : Core) : M101 :=
  p.m101
theorem buildM110 (p : Core) : M110 :=
  p.m110 (buildM101 p) (buildM102 p)
theorem buildM129 (p : Core) : M129 :=
  p.m129
theorem buildM130 (p : Core) : M130 :=
  p.m130 (buildM129 p)
theorem buildM501 (p : Core) : M501 :=
  p.m501 (buildM101 p) (buildM102 p) (buildM110 p) (buildM130 p)
theorem buildM125 (p : Core) : M125 :=
  p.m125
theorem buildM502 (p : Core) : M502 :=
  p.m502 (buildM125 p)
theorem buildM126 (p : Core) : M126 :=
  p.m126 (buildM125 p)
theorem buildM200 (p : Core) : M200 :=
  p.m200
theorem buildM202 (p : Core) : M202 :=
  p.m202
theorem buildM201 (p : Core) : M201 :=
  p.m201 (buildM200 p) (buildM202 p)
theorem buildM203 (p : Core) : M203 :=
  p.m203
theorem buildM401 (p : Core) : M401 :=
  p.m401 (buildM201 p) (buildM202 p)
theorem buildM402 (p : Core) : M402 :=
  p.m402 (buildM401 p) (buildM126 p)
theorem buildM405 (p : Core) : M405 :=
  p.m405
theorem buildM407 (p : Core) : M407 :=
  p.m407
theorem buildM121 (p : Core) : M121 :=
  p.m121
theorem buildM122 (p : Core) : M122 :=
  p.m122 (buildM121 p)
theorem buildM408 (p : Core) : M408 :=
  p.m408 (buildM121 p) (buildM122 p)
theorem buildM409 (p : Core) : M409 :=
  p.m409 (buildM405 p) (buildM407 p) (buildM408 p) (buildM121 p) (buildM122 p)
theorem buildM410 (p : Core) : M410 :=
  p.m410 (buildM401 p) (buildM402 p) (buildM405 p) (buildM409 p)
theorem buildM204 (p : Core) : M204 :=
  p.m204 (buildM201 p) (buildM203 p) (buildM410 p) (buildM401 p)
theorem buildM127 (p : Core) : M127 :=
  p.m127 (buildM126 p)
theorem buildM128 (p : Core) : M128 :=
  p.m128 (buildM127 p) (buildM201 p) (buildM202 p)
theorem buildM504 (p : Core) : M504 :=
  p.m504 (buildM501 p) (buildM502 p) (buildM126 p) (buildM204 p) (buildM203 p) (buildM128 p)
theorem buildM505 (p : Core) : M505 :=
  p.m505 (buildM501 p) (buildM504 p) (buildM128 p) (buildM129 p) (buildM201 p)
theorem buildM517 (p : Core) : M517 :=
  p.m517 (buildM101 p)
theorem buildM523 (p : Core) : M523 :=
  p.m523 (buildM517 p)
theorem buildM150 (p : Core) : M150 :=
  p.m150
theorem buildM151 (p : Core) : M151 :=
  p.m151 (buildM150 p)
theorem buildM152 (p : Core) : M152 :=
  p.m152
theorem buildM159 (p : Core) : M159 :=
  Sphere.Proofs.verifiedM159 (buildM151 p) (buildM152 p)
theorem buildM149 (p : Core) : M149 :=
  p.m149
theorem buildM170 (p : Core) : M170 :=
  p.m170
theorem buildM154 (p : Core) : M154 :=
  p.m154 (buildM149 p) (buildM170 p)
theorem buildM153 (p : Core) : M153 :=
  p.m153
theorem buildM155 (p : Core) : M155 :=
  p.m155 (buildM153 p)
theorem buildM156 (p : Core) : M156 :=
  p.m156 (buildM153 p) (buildM154 p) (buildM155 p) (buildM170 p)
theorem buildM157 (p : Core) : M157 :=
  p.m157 (buildM153 p) (buildM155 p) (buildM154 p) (buildM170 p)
theorem buildM160 (p : Core) : M160 :=
  p.m160
theorem buildM161 (p : Core) : M161 :=
  p.m161
theorem buildM162 (p : Core) : M162 :=
  p.m162
theorem buildM163 (p : Core) : M163 :=
  p.m163
theorem buildM164 (p : Core) : M164 :=
  p.m164
theorem buildM165 (p : Core) : M165 :=
  p.m165
theorem buildM166 (p : Core) : M166 :=
  p.m166
theorem buildM167 (p : Core) : M167 :=
  p.m167
theorem buildM168 (p : Core) : M168 :=
  p.m168
theorem buildM169 (p : Core) : M169 :=
  Sphere.Proofs.verifiedM169 (buildM160 p) (buildM161 p) (buildM162 p) (buildM163 p) (buildM164 p) (buildM165 p) (buildM166 p) (buildM167 p) (buildM168 p)
theorem buildM178 (p : Core) : M178 :=
  p.m178 (buildM170 p)
theorem buildM171 (p : Core) : M171 :=
  p.m171 (buildM170 p) (buildM178 p)
theorem buildM179 (p : Core) : M179 :=
  p.m179
theorem buildM180 (p : Core) : M180 :=
  p.m180 (buildM170 p) (buildM171 p) (buildM178 p) (buildM179 p)
theorem buildM181 (p : Core) : M181 :=
  p.m181 (buildM170 p)
theorem buildM182 (p : Core) : M182 :=
  p.m182 (buildM170 p)
theorem buildM183 (p : Core) : M183 :=
  p.m183 (buildM170 p) (buildM178 p)
theorem buildM172 (p : Core) : M172 :=
  p.m172 (buildM170 p) (buildM178 p) (buildM171 p)
theorem buildM184 (p : Core) : M184 :=
  p.m184 (buildM170 p) (buildM172 p)
theorem buildM158 (p : Core) : M158 :=
  p.m158 (buildM153 p) (buildM154 p) (buildM155 p)
theorem buildM173 (p : Core) : M173 :=
  p.m173 (buildM170 p) (buildM153 p)
theorem buildM174 (p : Core) : M174 :=
  p.m174
theorem buildM175 (p : Core) : M175 :=
  p.m175
theorem buildM176 (p : Core) : M176 :=
  p.m176 (buildM175 p)
theorem buildM177 (p : Core) : M177 :=
  Sphere.Proofs.verifiedM177 (buildM170 p) (buildM173 p) (buildM174 p) (buildM176 p)
theorem buildM185 (p : Core) : M185 :=
  p.m185 (buildM158 p) (buildM177 p)
theorem buildM186 (p : Core) : M186 :=
  Sphere.Proofs.verifiedM186 (buildM154 p) (buildM155 p) (buildM156 p) (buildM157 p) (buildM169 p) (buildM180 p) (buildM181 p) (buildM182 p) (buildM183 p) (buildM184 p) (buildM185 p)
theorem buildM187 : M187 :=
  Sphere.Proofs.verifiedM187
theorem buildM189 (p : Core) : M189 :=
  Sphere.Proofs.verifiedM189 (buildM517 p) (buildM186 p) (buildM187)
theorem buildM586 (p : Core) : M586 :=
  Sphere.Proofs.verifiedM586 (buildM159 p) (buildM189 p)
theorem buildM587 (p : Core) : M587 :=
  Sphere.Proofs.verifiedM587 (buildM159 p) (buildM189 p)
theorem buildM190 (p : Core) : M190 :=
  p.m190 (buildM517 p)
theorem buildM191 (p : Core) : M191 :=
  p.m191 (buildM517 p) (buildM153 p)
theorem buildM588 (p : Core) : M588 :=
  Sphere.Proofs.verifiedM588 (buildM517 p) (buildM190 p) (buildM191 p)
theorem buildM518 (p : Core) : M518 :=
  Sphere.Proofs.verifiedM518 (buildM101 p) (buildM517 p) (buildM586 p) (buildM587 p) (buildM588 p)
theorem buildM144 (p : Core) : M144 :=
  p.m144
theorem buildM145 (p : Core) : M145 :=
  p.m145
theorem buildM146 (p : Core) : M146 :=
  p.m146 (buildM144 p) (buildM145 p)
theorem buildM520 (p : Core) : M520 :=
  p.m520 (buildM517 p) (buildM130 p) (buildM146 p)
theorem buildM521 (p : Core) : M521 :=
  p.m521 (buildM517 p) (buildM125 p)
theorem buildM522 (p : Core) : M522 :=
  p.m522 (buildM518 p) (buildM520 p) (buildM521 p)
theorem buildM524 (p : Core) : M524 :=
  p.m524 (buildM523 p)
theorem buildM525 (p : Core) : M525 :=
  p.m525
theorem buildM526 (p : Core) : M526 :=
  p.m526 (buildM522 p) (buildM523 p) (buildM524 p) (buildM525 p)
theorem buildM507 (p : Core) : M507 :=
  p.m507
theorem buildM509 (p : Core) : M509 :=
  p.m509
theorem buildM508 (p : Core) : M508 :=
  p.m508
theorem buildM510 (p : Core) : M510 :=
  p.m510
theorem buildM511 (p : Core) : M511 :=
  p.m511 (buildM508 p) (buildM510 p)
theorem buildM512 (p : Core) : M512 :=
  p.m512 (buildM508 p) (buildM511 p)
theorem buildM527 (p : Core) : M527 :=
  p.m527 (buildM522 p) (buildM523 p) (buildM525 p)
theorem buildM529 (p : Core) : M529 :=
  p.m529 (buildM501 p) (buildM507 p) (buildM509 p) (buildM512 p) (buildM521 p) (buildM523 p) (buildM524 p) (buildM526 p) (buildM527 p)
theorem buildM530 (p : Core) : M530 :=
  p.m530 (buildM526 p) (buildM529 p) (buildM523 p)
theorem buildM532 (p : Core) : M532 :=
  p.m532 (buildM109 p) (buildM505 p) (buildM523 p) (buildM530 p)
theorem buildM531 (p : Core) : M531 :=
  p.m531 (buildM527 p) (buildM529 p)
theorem buildM533 (p : Core) : M533 :=
  p.m533 (buildM107 p) (buildM505 p) (buildM523 p) (buildM531 p)
theorem buildM589 (p : Core) : M589 :=
  p.m589
theorem buildM188 (p : Core) : M188 :=
  Sphere.Proofs.verifiedM188 (buildM150 p) (buildM186 p) (buildM187)
theorem buildM590 (p : Core) : M590 :=
  Sphere.Proofs.verifiedM590 (buildM159 p) (buildM188 p)
theorem buildM192 (p : Core) : M192 :=
  p.m192 (buildM153 p)
theorem buildM591 (p : Core) : M591 :=
  Sphere.Proofs.verifiedM591 (buildM159 p) (buildM188 p) (buildM192 p)
theorem buildM519 (p : Core) : M519 :=
  Sphere.Proofs.verifiedM519 (buildM101 p) (buildM589 p) (buildM590 p) (buildM591 p)
theorem buildM534 (p : Core) : M534 :=
  p.m534 (buildM130 p) (buildM146 p) (buildM519 p)
theorem buildM535 (p : Core) : M535 :=
  p.m535 (buildM125 p) (buildM534 p)
theorem buildM536 (p : Core) : M536 :=
  p.m536 (buildM535 p)
theorem buildM537 (p : Core) : M537 :=
  p.m537 (buildM519 p) (buildM534 p) (buildM535 p)
theorem buildM538 (p : Core) : M538 :=
  p.m538 (buildM537 p)
theorem buildM539 (p : Core) : M539 :=
  p.m539 (buildM535 p) (buildM536 p) (buildM537 p) (buildM538 p)
theorem buildM540 (p : Core) : M540 :=
  p.m540 (buildM536 p) (buildM538 p)
theorem buildM541 (p : Core) : M541 :=
  p.m541 (buildM519 p) (buildM534 p) (buildM535 p) (buildM537 p) (buildM538 p) (buildM539 p) (buildM540 p)
theorem buildM542 (p : Core) : M542 :=
  p.m542 (buildM534 p) (buildM535 p) (buildM536 p) (buildM538 p) (buildM539 p) (buildM540 p) (buildM541 p)
theorem buildM543 (p : Core) : M543 :=
  p.m543 (buildM501 p) (buildM507 p) (buildM509 p) (buildM512 p) (buildM534 p) (buildM538 p) (buildM539 p) (buildM542 p)
theorem buildM551 (p : Core) : M551 :=
  p.m551 (buildM534 p)
theorem buildM552 (p : Core) : M552 :=
  p.m552 (buildM109 p) (buildM505 p) (buildM507 p) (buildM536 p) (buildM539 p) (buildM543 p) (buildM551 p)
theorem buildM550 (p : Core) : M550 :=
  p.m550 (buildM538 p)
theorem buildM553 (p : Core) : M553 :=
  p.m553 (buildM108 p) (buildM505 p) (buildM507 p) (buildM536 p) (buildM539 p) (buildM543 p) (buildM550 p)
theorem buildM554 (p : Core) : M554 :=
  p.m554 (buildM108 p) (buildM505 p) (buildM507 p) (buildM536 p) (buildM539 p) (buildM543 p) (buildM550 p)
theorem buildM544 (p : Core) : M544 :=
  p.m544 (buildM501 p) (buildM507 p) (buildM509 p) (buildM512 p) (buildM534 p) (buildM538 p) (buildM541 p) (buildM542 p)
theorem buildM555 (p : Core) : M555 :=
  p.m555 (buildM107 p) (buildM505 p) (buildM507 p) (buildM541 p) (buildM544 p) (buildM550 p)
theorem buildM124 (p : Core) : M124 :=
  p.m124
theorem buildM301 (p : Core) : M301 :=
  p.m301
theorem buildM303 (p : Core) : M303 :=
  p.m303 (buildM301 p) (buildM101 p)
theorem buildM308 (p : Core) : M308 :=
  p.m308
theorem buildM309 (p : Core) : M309 :=
  p.m309 (buildM303 p) (buildM308 p)
theorem buildM320 (p : Core) : M320 :=
  p.m320
theorem buildM513 (p : Core) : M513 :=
  p.m513
theorem buildM514 (p : Core) : M514 :=
  p.m514 (buildM508 p) (buildM513 p)
theorem buildM310 (p : Core) : M310 :=
  p.m310 (buildM309 p) (buildM129 p) (buildM130 p) (buildM101 p)
theorem buildM322 (p : Core) : M322 :=
  p.m322 (buildM309 p) (buildM310 p) (buildM320 p) (buildM129 p)
theorem buildM323 (p : Core) : M323 :=
  p.m323 (buildM322 p) (buildM101 p) (buildM301 p)
theorem buildM302 (p : Core) : M302 :=
  p.m302 (buildM301 p)
theorem buildM321 (p : Core) : M321 :=
  p.m321 (buildM302 p) (buildM303 p) (buildM320 p)
theorem buildM324 (p : Core) : M324 :=
  p.m324 (buildM321 p) (buildM302 p) (buildM320 p)
theorem buildM325 (p : Core) : M325 :=
  p.m325 (buildM320 p) (buildM322 p) (buildM323 p) (buildM324 p) (buildM146 p) (buildM310 p)
theorem buildM566 (p : Core) : M566 :=
  p.m566 (buildM310 p) (buildM320 p) (buildM322 p) (buildM325 p) (buildM507 p) (buildM509 p) (buildM512 p)
theorem buildM567 (p : Core) : M567 :=
  p.m567 (buildM122 p) (buildM124 p) (buildM309 p) (buildM320 p) (buildM501 p) (buildM514 p) (buildM566 p)
theorem buildM568 (p : Core) : M568 :=
  Sphere.Proofs.verifiedM568 (buildM108 p) (buildM505 p) (buildM567 p)
theorem buildM351 (p : Core) : M351 :=
  p.m351
theorem buildM350 (p : Core) : M350 :=
  p.m350
theorem buildM307 (p : Core) : M307 :=
  p.m307
theorem buildM352 (p : Core) : M352 :=
  p.m352 (buildM307 p)
theorem buildM353 (p : Core) : M353 :=
  p.m353
theorem buildM354 (p : Core) : M354 :=
  p.m354 (buildM353 p)
theorem buildM355 (p : Core) : M355 :=
  p.m355 (buildM307 p)
theorem buildM356 (p : Core) : M356 :=
  p.m356 (buildM350 p) (buildM351 p) (buildM352 p) (buildM354 p) (buildM355 p) (buildM122 p)
theorem buildM332 (p : Core) : M332 :=
  p.m332
theorem buildM334 (p : Core) : M334 :=
  p.m334 (buildM301 p)
theorem buildM335 (p : Core) : M335 :=
  p.m335 (buildM334 p) (buildM301 p)
theorem buildM336 (p : Core) : M336 :=
  p.m336 (buildM307 p) (buildM335 p)
theorem buildM337 (p : Core) : M337 :=
  p.m337 (buildM307 p)
theorem buildM338 (p : Core) : M338 :=
  p.m338 (buildM307 p)
theorem buildM339 (p : Core) : M339 :=
  p.m339 (buildM334 p) (buildM335 p) (buildM337 p) (buildM338 p)
theorem buildM340 (p : Core) : M340 :=
  p.m340 (buildM307 p) (buildM335 p)
theorem buildM341 (p : Core) : M341 :=
  p.m341 (buildM336 p) (buildM337 p) (buildM338 p) (buildM339 p) (buildM340 p)
theorem buildM342 (p : Core) : M342 :=
  p.m342 (buildM336 p) (buildM337 p) (buildM338 p) (buildM339 p) (buildM340 p)
theorem buildM343 (p : Core) : M343 :=
  p.m343 (buildM307 p)
theorem buildM344 (p : Core) : M344 :=
  p.m344 (buildM343 p) (buildM307 p)
theorem buildM345 (p : Core) : M345 :=
  p.m345 (buildM343 p) (buildM344 p) (buildM336 p) (buildM338 p)
theorem buildM346 (p : Core) : M346 :=
  p.m346 (buildM336 p) (buildM338 p) (buildM307 p)
theorem buildM347 (p : Core) : M347 :=
  p.m347 (buildM332 p) (buildM334 p) (buildM335 p) (buildM341 p) (buildM342 p) (buildM345 p) (buildM346 p)
theorem buildM569 (p : Core) : M569 :=
  p.m569 (buildM121 p) (buildM122 p) (buildM124 p) (buildM347 p) (buildM351 p)
theorem buildM572 (p : Core) : M572 :=
  p.m572 (buildM129 p)
theorem buildM570 (p : Core) : M570 :=
  p.m570 (buildM122 p)
theorem buildM571 (p : Core) : M571 :=
  p.m571 (buildM569 p) (buildM570 p)
theorem buildM573 (p : Core) : M573 :=
  p.m573 (buildM122 p) (buildM569 p) (buildM570 p) (buildM571 p) (buildM572 p)
theorem buildM574 (p : Core) : M574 :=
  p.m574 (buildM356 p) (buildM569 p) (buildM572 p) (buildM573 p)
theorem buildM575 (p : Core) : M575 :=
  p.m575 (buildM353 p) (buildM569 p) (buildM573 p) (buildM574 p)
theorem buildM576 (p : Core) : M576 :=
  p.m576 (buildM572 p) (buildM575 p)
theorem buildM577 (p : Core) : M577 :=
  p.m577 (buildM124 p) (buildM351 p) (buildM575 p) (buildM576 p)
theorem buildM578 (p : Core) : M578 :=
  p.m578 (buildM351 p) (buildM356 p) (buildM569 p) (buildM576 p) (buildM577 p)
theorem buildM580 (p : Core) : M580 :=
  p.m580 (buildM351 p) (buildM572 p) (buildM576 p)
theorem buildM581 (p : Core) : M581 :=
  p.m581 (buildM125 p) (buildM576 p) (buildM577 p) (buildM580 p)
theorem buildM583 (p : Core) : M583 :=
  p.m583 (buildM351 p) (buildM501 p)
theorem buildM582 (p : Core) : M582 :=
  p.m582 (buildM501 p) (buildM507 p) (buildM512 p) (buildM578 p) (buildM580 p) (buildM581 p) (buildM583 p)
theorem buildM584 (p : Core) : M584 :=
  p.m584 (buildM122 p) (buildM124 p) (buildM501 p) (buildM514 p) (buildM582 p) (buildM583 p)
theorem buildM585 (p : Core) : M585 :=
  Sphere.Proofs.verifiedM585 (buildM108 p) (buildM505 p) (buildM584 p)
theorem buildM601 (p : Core) : M601 :=
  p.m601
theorem buildM603 (p : Core) : M603 :=
  p.m603 (buildM601 p)
theorem buildM604 (p : Core) : M604 :=
  p.m604 (buildM601 p)
theorem buildM605 (p : Core) : M605 :=
  p.m605 (buildM601 p)
theorem buildM606 (p : Core) : M606 :=
  p.m606 (buildM603 p) (buildM604 p) (buildM605 p)
theorem buildM205 (p : Core) : M205 :=
  p.m205
theorem buildM206 (p : Core) : M206 :=
  p.m206 (buildM205 p) (buildM202 p)
theorem buildM207 (p : Core) : M207 :=
  p.m207
theorem buildM208 (p : Core) : M208 :=
  p.m208
theorem buildM209 (p : Core) : M209 :=
  p.m209 (buildM206 p) (buildM207 p) (buildM208 p) (buildM202 p) (buildM205 p)
theorem buildM210 (p : Core) : M210 :=
  p.m210 (buildM209 p) (buildM203 p)
theorem buildM211 (p : Core) : M211 :=
  p.m211 (buildM201 p) (buildM203 p) (buildM210 p)
theorem buildM607 (p : Core) : M607 :=
  p.m607 (buildM106 p) (buildM606 p) (buildM211 p)
theorem buildM611 (p : Core) : M611 :=
  p.m611
theorem buildM610 (p : Core) : M610 :=
  p.m610 (buildM125 p) (buildM129 p) (buildM130 p)
theorem buildM612 (p : Core) : M612 :=
  p.m612 (buildM610 p) (buildM611 p) (buildM130 p)
theorem buildM613 (p : Core) : M613 :=
  p.m613 (buildM610 p) (buildM612 p)
theorem buildM614 (p : Core) : M614 :=
  p.m614 (buildM610 p) (buildM612 p)
theorem buildM616 (p : Core) : M616 :=
  p.m616 (buildM606 p) (buildM610 p) (buildM612 p) (buildM613 p)
theorem buildM617 (p : Core) : M617 :=
  p.m617 (buildM606 p) (buildM611 p) (buildM612 p) (buildM613 p) (buildM614 p) (buildM616 p)
theorem buildM615 (p : Core) : M615 :=
  p.m615 (buildM613 p)
theorem buildM503 (p : Core) : M503 :=
  p.m503 (buildM129 p) (buildM130 p)
theorem buildM618 (p : Core) : M618 :=
  p.m618 (buildM615 p) (buildM617 p) (buildM503 p) (buildM606 p) (buildM612 p) (buildM610 p)
theorem buildM212 (p : Core) : M212 :=
  p.m212 (buildM209 p) (buildM203 p) (buildM126 p) (buildM129 p) (buildM101 p) (buildM201 p) (buildM202 p)
theorem buildM619 (p : Core) : M619 :=
  p.m619 (buildM617 p) (buildM618 p) (buildM212 p) (buildM128 p) (buildM203 p) (buildM201 p) (buildM211 p)
theorem buildM620 (p : Core) : M620 :=
  Sphere.Proofs.verifiedM620 (buildM619 p) (buildM505 p) (buildM107 p)
theorem buildM621 (p : Core) : M621 :=
  p.m621 (buildM610 p) (buildM616 p)
theorem buildM622 (p : Core) : M622 :=
  p.m622 (buildM610 p) (buildM612 p) (buildM614 p) (buildM615 p) (buildM621 p)
theorem buildM623 (p : Core) : M623 :=
  p.m623 (buildM610 p) (buildM621 p) (buildM615 p) (buildM622 p) (buildM613 p) (buildM612 p)
theorem buildM624 (p : Core) : M624 :=
  p.m624 (buildM606 p) (buildM610 p) (buildM613 p) (buildM621 p)
theorem buildM625 (p : Core) : M625 :=
  p.m625 (buildM611 p) (buildM615 p) (buildM621 p) (buildM622 p) (buildM623 p) (buildM624 p) (buildM610 p) (buildM612 p) (buildM613 p)
theorem buildM626 (p : Core) : M626 :=
  p.m626 (buildM625 p) (buildM212 p) (buildM503 p) (buildM128 p) (buildM203 p) (buildM201 p) (buildM211 p)
theorem buildM627 (p : Core) : M627 :=
  Sphere.Proofs.verifiedM627 (buildM626 p) (buildM505 p) (buildM103 p)
theorem buildM901 (p : Core) : M901 :=
  Sphere.Proofs.verifiedM901 (buildM103 p) (buildM106 p) (buildM107 p) (buildM108 p) (buildM109 p) (buildM532 p) (buildM533 p) (buildM552 p) (buildM553 p) (buildM554 p) (buildM555 p) (buildM568 p) (buildM585 p) (buildM607 p) (buildM620 p) (buildM627 p)
theorem buildM710 (p : Core) : M710 :=
  p.m710
theorem buildM711 (p : Core) : M711 :=
  p.m711
theorem buildM430 (p : Core) : M430 :=
  p.m430
theorem buildM432 (p : Core) : M432 :=
  p.m432
theorem buildM712 (p : Core) : M712 :=
  p.m712 (buildM320 p) (buildM711 p) (buildM430 p) (buildM432 p)
theorem buildM713 (p : Core) : M713 :=
  p.m713 (buildM711 p)
theorem buildM714 (p : Core) : M714 :=
  p.m714 (buildM711 p)
theorem buildM715 (p : Core) : M715 :=
  p.m715
theorem buildM716 (p : Core) : M716 :=
  p.m716 (buildM710 p) (buildM711 p) (buildM712 p) (buildM713 p) (buildM714 p) (buildM715 p)
theorem buildM717 (p : Core) : M717 :=
  p.m717 (buildM716 p) (buildM320 p)
theorem buildM718 (p : Core) : M718 :=
  Sphere.Proofs.verifiedM718 (buildM717 p) (buildM401 p)
theorem buildM412 (p : Core) : M412 :=
  p.m412 (buildM408 p) (buildM405 p) (buildM121 p) (buildM122 p)
theorem buildM413 (p : Core) : M413 :=
  p.m413
theorem buildM414 (p : Core) : M414 :=
  p.m414 (buildM405 p)
theorem buildM415 (p : Core) : M415 :=
  p.m415 (buildM412 p) (buildM413 p) (buildM414 p) (buildM201 p) (buildM122 p) (buildM405 p)
theorem buildM348 (p : Core) : M348 :=
  p.m348 (buildM102 p)
theorem buildM416 (p : Core) : M416 :=
  p.m416 (buildM405 p)
theorem buildM304 (p : Core) : M304 :=
  p.m304
theorem buildM417 (p : Core) : M417 :=
  p.m417 (buildM304 p) (buildM121 p)
theorem buildM418 (p : Core) : M418 :=
  p.m418 (buildM121 p)
theorem buildM419 (p : Core) : M419 :=
  p.m419 (buildM417 p) (buildM418 p)
theorem buildM420 (p : Core) : M420 :=
  p.m420 (buildM418 p) (buildM419 p)
theorem buildM326 (p : Core) : M326 :=
  p.m326
theorem buildM306 (p : Core) : M306 :=
  p.m306
theorem buildM327 (p : Core) : M327 :=
  p.m327 (buildM306 p)
theorem buildM305 (p : Core) : M305 :=
  p.m305 (buildM304 p)
theorem buildM328 (p : Core) : M328 :=
  p.m328 (buildM304 p) (buildM305 p)
theorem buildM329 (p : Core) : M329 :=
  p.m329
theorem buildM330 (p : Core) : M330 :=
  p.m330 (buildM329 p)
theorem buildM331 (p : Core) : M331 :=
  p.m331
theorem buildM333 (p : Core) : M333 :=
  p.m333 (buildM326 p) (buildM327 p) (buildM328 p) (buildM330 p) (buildM331 p) (buildM332 p)
theorem buildM421 (p : Core) : M421 :=
  p.m421 (buildM416 p) (buildM417 p) (buildM418 p) (buildM420 p) (buildM326 p) (buildM333 p) (buildM122 p)
theorem buildM422 (p : Core) : M422 :=
  p.m422
theorem buildM423 (p : Core) : M423 :=
  p.m423 (buildM405 p) (buildM416 p) (buildM421 p) (buildM422 p) (buildM121 p) (buildM122 p)
theorem buildM426 (p : Core) : M426 :=
  p.m426 (buildM348 p) (buildM402 p) (buildM405 p) (buildM416 p) (buildM423 p)
theorem buildM719 (p : Core) : M719 :=
  p.m719 (buildM126 p) (buildM415 p) (buildM426 p) (buildM211 p)
theorem buildM720 (p : Core) : M720 :=
  p.m720 (buildM415 p)
theorem buildM721 (p : Core) : M721 :=
  p.m721 (buildM202 p) (buildM401 p) (buildM201 p)
theorem buildM722 (p : Core) : M722 :=
  p.m722
theorem buildM428 (p : Core) : M428 :=
  p.m428 (buildM405 p)
theorem buildM429 (p : Core) : M429 :=
  p.m429
theorem buildM431 (p : Core) : M431 :=
  p.m431 (buildM405 p)
theorem buildM723 (p : Core) : M723 :=
  p.m723 (buildM428 p) (buildM429 p) (buildM430 p) (buildM431 p) (buildM432 p)
theorem buildM724 (p : Core) : M724 :=
  p.m724 (buildM719 p) (buildM720 p) (buildM721 p) (buildM722 p) (buildM723 p)
theorem buildM725 (p : Core) : M725 :=
  p.m725
theorem buildM726 (p : Core) : M726 :=
  Sphere.Proofs.verifiedM726 (buildM724 p) (buildM725 p)
theorem buildM411 (p : Core) : M411 :=
  p.m411 (buildM410 p) (buildM126 p) (buildM202 p) (buildM201 p)
theorem buildM727 (p : Core) : M727 :=
  p.m727 (buildM411 p) (buildM415 p)
theorem buildM427 (p : Core) : M427 :=
  p.m427 (buildM405 p)
theorem buildM728 (p : Core) : M728 :=
  p.m728 (buildM427 p)
theorem buildM729 (p : Core) : M729 :=
  p.m729 (buildM428 p) (buildM429 p) (buildM430 p) (buildM431 p) (buildM432 p)
theorem buildM730 (p : Core) : M730 :=
  p.m730 (buildM428 p) (buildM429 p) (buildM430 p) (buildM431 p)
theorem buildM731 (p : Core) : M731 :=
  p.m731
theorem buildM732 (p : Core) : M732 :=
  p.m732 (buildM202 p) (buildM401 p) (buildM201 p)
theorem buildM733 (p : Core) : M733 :=
  p.m733 (buildM202 p) (buildM401 p) (buildM201 p)
theorem buildM734 (p : Core) : M734 :=
  p.m734 (buildM416 p) (buildM423 p) (buildM426 p) (buildM428 p)
theorem buildM735 (p : Core) : M735 :=
  p.m735 (buildM719 p) (buildM727 p) (buildM728 p) (buildM729 p) (buildM730 p) (buildM731 p) (buildM732 p) (buildM733 p) (buildM734 p) (buildM402 p) (buildM428 p)
theorem buildM736 (p : Core) : M736 :=
  p.m736 (buildM735 p)
theorem buildM902 (p : Core) : M902 :=
  Sphere.Proofs.verifiedM902 (buildM718 p) (buildM726 p) (buildM736 p)
theorem buildM441 (p : Core) : M441 :=
  p.m441 (buildM410 p)
theorem buildM433 (p : Core) : M433 :=
  p.m433 (buildM407 p)
theorem buildM434 (p : Core) : M434 :=
  p.m434 (buildM433 p) (buildM407 p) (buildM201 p)
theorem buildM442 (p : Core) : M442 :=
  p.m442 (buildM441 p) (buildM434 p) (buildM202 p) (buildM201 p)
theorem buildM435 (p : Core) : M435 :=
  p.m435 (buildM407 p)
theorem buildM436 (p : Core) : M436 :=
  p.m436
theorem buildM437 (p : Core) : M437 :=
  p.m437 (buildM435 p) (buildM436 p) (buildM427 p) (buildM405 p) (buildM402 p) (buildM121 p) (buildM122 p)
theorem buildM443 (p : Core) : M443 :=
  p.m443 (buildM441 p) (buildM437 p)
theorem buildM406 (p : Core) : M406 :=
  p.m406
theorem buildM444 (p : Core) : M444 :=
  p.m444 (buildM406 p) (buildM201 p) (buildM202 p)
theorem buildM445 (p : Core) : M445 :=
  p.m445 (buildM443 p) (buildM444 p) (buildM410 p) (buildM202 p) (buildM201 p)
theorem buildM446 (p : Core) : M446 :=
  p.m446 (buildM405 p) (buildM406 p) (buildM201 p) (buildM202 p)
theorem buildM447 (p : Core) : M447 :=
  p.m447 (buildM445 p) (buildM446 p) (buildM405 p) (buildM102 p)
theorem buildM448 (p : Core) : M448 :=
  p.m448 (buildM405 p) (buildM121 p) (buildM122 p)
theorem buildM449 (p : Core) : M449 :=
  p.m449 (buildM401 p)
theorem buildM450 (p : Core) : M450 :=
  p.m450 (buildM202 p) (buildM201 p)
theorem buildM451 (p : Core) : M451 :=
  p.m451
theorem buildM452 (p : Core) : M452 :=
  p.m452 (buildM443 p) (buildM444 p) (buildM448 p) (buildM449 p) (buildM450 p) (buildM451 p) (buildM402 p) (buildM401 p) (buildM442 p)
theorem buildM461 (p : Core) : M461 :=
  p.m461 (buildM411 p)
theorem buildM438 (p : Core) : M438 :=
  p.m438 (buildM407 p)
theorem buildM439 (p : Core) : M439 :=
  p.m439
theorem buildM440 (p : Core) : M440 :=
  p.m440 (buildM438 p) (buildM439 p) (buildM427 p) (buildM437 p) (buildM411 p) (buildM402 p) (buildM405 p)
theorem buildM462 (p : Core) : M462 :=
  p.m462 (buildM434 p) (buildM437 p) (buildM440 p) (buildM102 p)
theorem buildM453 (p : Core) : M453 :=
  p.m453 (buildM125 p)
theorem buildM454 (p : Core) : M454 :=
  p.m454
theorem buildM455 (p : Core) : M455 :=
  p.m455
theorem buildM456 (p : Core) : M456 :=
  p.m456 (buildM455 p)
theorem buildM457 (p : Core) : M457 :=
  p.m457 (buildM453 p) (buildM454 p) (buildM456 p) (buildM125 p)
theorem buildM463 (p : Core) : M463 :=
  p.m463 (buildM457 p) (buildM126 p) (buildM202 p) (buildM437 p) (buildM201 p)
theorem buildM464 (p : Core) : M464 :=
  p.m464 (buildM434 p) (buildM437 p) (buildM440 p)
theorem buildM458 (p : Core) : M458 :=
  p.m458 (buildM437 p) (buildM201 p) (buildM202 p)
theorem buildM465 (p : Core) : M465 :=
  p.m465 (buildM458 p) (buildM437 p)
theorem buildM466 (p : Core) : M466 :=
  p.m466 (buildM442 p) (buildM443 p) (buildM447 p) (buildM452 p) (buildM461 p) (buildM462 p) (buildM463 p) (buildM464 p) (buildM465 p)
theorem buildM702 (p : Core) : M702 :=
  p.m702 (buildM410 p) (buildM437 p) (buildM466 p)
theorem buildM701 (p : Core) : M701 :=
  p.m701
theorem buildM703 (p : Core) : M703 :=
  p.m703 (buildM701 p)
theorem buildM704 (p : Core) : M704 :=
  p.m704 (buildM702 p) (buildM703 p) (buildM121 p) (buildM122 p) (buildM402 p) (buildM416 p)
theorem buildM706 (p : Core) : M706 :=
  p.m706 (buildM701 p) (buildM202 p) (buildM201 p)
theorem buildM705 (p : Core) : M705 :=
  p.m705
theorem buildM707 (p : Core) : M707 :=
  p.m707 (buildM701 p) (buildM705 p) (buildM401 p)
theorem buildM708 (p : Core) : M708 :=
  p.m708 (buildM706 p) (buildM707 p)
theorem buildM709 (p : Core) : M709 :=
  p.m709 (buildM704 p) (buildM708 p) (buildM126 p)
theorem buildM104 (p : Core) : M104 :=
  p.m104 (buildM102 p)
theorem buildM105 (p : Core) : M105 :=
  p.m105 (buildM102 p)
theorem buildM903 (p : Core) : M903 :=
  Sphere.Proofs.verifiedM903 (buildM901 p) (buildM902 p) (buildM466 p) (buildM709 p) (buildM104 p) (buildM105 p) (buildM103 p)
theorem buildM904 (p : Core) : M904 :=
  Sphere.Proofs.verifiedM904 (buildM901 p) (buildM903 p) (buildM105 p)
theorem buildM123 (p : Portfolio) : M123 :=
  p.m123
theorem buildM131 (p : Portfolio) : M131 :=
  p.m131
theorem buildM132 (p : Portfolio) : M132 :=
  p.m132
theorem buildM133 (p : Portfolio) : M133 :=
  p.m133
theorem buildM134 (p : Portfolio) : M134 :=
  p.m134 (buildM201 p.core) (buildM202 p.core)
theorem buildM135 (p : Portfolio) : M135 :=
  p.m135
theorem buildM136 (p : Portfolio) : M136 :=
  p.m136
theorem buildM137 (p : Portfolio) : M137 :=
  p.m137 (buildM136 p)
theorem buildM138 (p : Portfolio) : M138 :=
  p.m138 (buildM130 p.core) (buildM137 p)
theorem buildM139 (p : Portfolio) : M139 :=
  p.m139 (buildM136 p)
theorem buildM140 (p : Portfolio) : M140 :=
  p.m140 (buildM132 p)
theorem buildM141 (p : Portfolio) : M141 :=
  p.m141
theorem buildM142 (p : Portfolio) : M142 :=
  p.m142 (buildM141 p)
theorem buildM143 (p : Portfolio) : M143 :=
  p.m143 (buildM142 p)
theorem buildM147 (p : Portfolio) : M147 :=
  p.m147 (buildM138 p)
theorem buildM148 (p : Portfolio) : M148 :=
  p.m148 (buildM133 p)
theorem buildM111 (p : Portfolio) : M111 :=
  p.m111 (buildM101 p.core) (buildM102 p.core) (buildM107 p.core)
theorem buildM112 (p : Portfolio) : M112 :=
  p.m112 (buildM101 p.core) (buildM102 p.core) (buildM103 p.core) (buildM108 p.core)
theorem buildM113 (p : Portfolio) : M113 :=
  Sphere.Proofs.verifiedM113 (buildM901 p.core) (buildM111 p) (buildM112 p)
theorem buildM213 (p : Portfolio) : M213 :=
  p.m213 (buildM203 p.core) (buildM210 p.core)
theorem buildM214 (p : Portfolio) : M214 :=
  p.m214 (buildM205 p.core) (buildM206 p.core) (buildM207 p.core) (buildM208 p.core)
theorem buildM215 (p : Portfolio) : M215 :=
  p.m215 (buildM213 p) (buildM214 p) (buildM126 p.core) (buildM129 p.core) (buildM128 p.core) (buildM201 p.core)
theorem buildM216 (p : Portfolio) : M216 :=
  p.m216 (buildM203 p.core)
theorem buildM217 (p : Portfolio) : M217 :=
  p.m217
theorem buildM218 (p : Portfolio) : M218 :=
  p.m218 (buildM201 p.core) (buildM202 p.core)
theorem buildM219 (p : Portfolio) : M219 :=
  p.m219
theorem buildM220 (p : Portfolio) : M220 :=
  p.m220 (buildM201 p.core) (buildM202 p.core) (buildM219 p)
theorem buildM221 (p : Portfolio) : M221 :=
  p.m221 (buildM217 p)
theorem buildM228 (p : Portfolio) : M228 :=
  p.m228 (buildM205 p.core)
theorem buildM222 (p : Portfolio) : M222 :=
  p.m222 (buildM205 p.core) (buildM206 p.core) (buildM228 p) (buildM221 p)
theorem buildM223 (p : Portfolio) : M223 :=
  p.m223 (buildM205 p.core) (buildM206 p.core) (buildM228 p) (buildM221 p)
theorem buildM224 (p : Portfolio) : M224 :=
  p.m224 (buildM210 p.core) (buildM217 p)
theorem buildM225 (p : Portfolio) : M225 :=
  p.m225 (buildM205 p.core) (buildM206 p.core) (buildM228 p)
theorem buildM226 (p : Portfolio) : M226 :=
  p.m226 (buildM224 p) (buildM225 p)
theorem buildM227 (p : Portfolio) : M227 :=
  p.m227 (buildM204 p.core) (buildM210 p.core) (buildM211 p.core) (buildM226 p) (buildM903 p.core) (buildM105 p.core) (buildM201 p.core) (buildM203 p.core)
theorem buildM311 (p : Portfolio) : M311 :=
  p.m311 (buildM303 p.core) (buildM121 p.core)
theorem buildM312 (p : Portfolio) : M312 :=
  p.m312 (buildM303 p.core) (buildM305 p.core) (buildM306 p.core) (buildM311 p) (buildM121 p.core)
theorem buildM313 (p : Portfolio) : M313 :=
  p.m313 (buildM303 p.core)
theorem buildM314 (p : Portfolio) : M314 :=
  p.m314
theorem buildM315 (p : Portfolio) : M315 :=
  p.m315 (buildM311 p) (buildM313 p) (buildM314 p) (buildM303 p.core) (buildM320 p.core)
theorem buildM316 (p : Portfolio) : M316 :=
  p.m316 (buildM303 p.core)
theorem buildM317 (p : Portfolio) : M317 :=
  p.m317 (buildM303 p.core)
theorem buildM318 (p : Portfolio) : M318 :=
  p.m318 (buildM315 p) (buildM316 p) (buildM317 p)
theorem buildM319 (p : Portfolio) : M319 :=
  p.m319 (buildM303 p.core)
theorem buildM349 (p : Portfolio) : M349 :=
  p.m349 (buildM347 p.core) (buildM348 p.core) (buildM122 p.core)
theorem buildM403 (p : Portfolio) : M403 :=
  p.m403
theorem buildM404 (p : Portfolio) : M404 :=
  p.m404
theorem buildM424 (p : Portfolio) : M424 :=
  p.m424 (buildM416 p.core) (buildM423 p.core)
theorem buildM425 (p : Portfolio) : M425 :=
  p.m425 (buildM420 p.core) (buildM421 p.core) (buildM422 p.core) (buildM416 p.core) (buildM122 p.core)
theorem buildM459 (p : Portfolio) : M459 :=
  p.m459 (buildM406 p.core) (buildM205 p.core)
theorem buildM460 (p : Portfolio) : M460 :=
  p.m460 (buildM458 p.core) (buildM459 p) (buildM444 p.core) (buildM446 p.core) (buildM201 p.core)
theorem buildM506 (p : Portfolio) : M506 :=
  p.m506 (buildM501 p.core) (buildM502 p.core) (buildM125 p.core) (buildM129 p.core) (buildM204 p.core) (buildM203 p.core) (buildM128 p.core)
theorem buildM515 (p : Portfolio) : M515 :=
  p.m515 (buildM125 p.core)
theorem buildM516 (p : Portfolio) : M516 :=
  p.m516 (buildM515 p)
theorem buildM528 (p : Portfolio) : M528 :=
  p.m528 (buildM507 p.core) (buildM509 p.core) (buildM512 p.core) (buildM518 p.core) (buildM520 p.core) (buildM521 p.core) (buildM523 p.core) (buildM524 p.core) (buildM525 p.core) (buildM526 p.core) (buildM527 p.core)
theorem buildM545 (p : Portfolio) : M545 :=
  p.m545 (buildM507 p.core) (buildM534 p.core) (buildM535 p.core) (buildM537 p.core)
theorem buildM546 (p : Portfolio) : M546 :=
  p.m546 (buildM536 p.core)
theorem buildM547 (p : Portfolio) : M547 :=
  p.m547 (buildM535 p.core)
theorem buildM548 (p : Portfolio) : M548 :=
  p.m548
theorem buildM549 (p : Portfolio) : M549 :=
  p.m549 (buildM507 p.core) (buildM509 p.core) (buildM512 p.core) (buildM519 p.core) (buildM534 p.core) (buildM535 p.core) (buildM536 p.core) (buildM537 p.core) (buildM546 p) (buildM547 p) (buildM548 p)
theorem buildM556 (p : Portfolio) : M556 :=
  p.m556 (buildM205 p.core) (buildM446 p.core)
theorem buildM592 (p : Portfolio) : M592 :=
  p.m592
theorem buildM593 (p : Portfolio) : M593 :=
  p.m593
theorem buildM594 (p : Portfolio) : M594 :=
  p.m594
theorem buildM595 (p : Portfolio) : M595 :=
  p.m595 (buildM594 p) (buildM101 p.core)
theorem buildM557 (p : Portfolio) : M557 :=
  Sphere.Proofs.verifiedM557 (buildM592 p) (buildM593 p) (buildM594 p) (buildM595 p)
theorem buildM558 (p : Portfolio) : M558 :=
  p.m558 (buildM519 p.core) (buildM557 p)
theorem buildM559 (p : Portfolio) : M559 :=
  p.m559 (buildM125 p.core) (buildM558 p)
theorem buildM560 (p : Portfolio) : M560 :=
  p.m560 (buildM201 p.core) (buildM556 p) (buildM558 p) (buildM559 p)
theorem buildM561 (p : Portfolio) : M561 :=
  p.m561 (buildM124 p.core) (buildM202 p.core)
theorem buildM562 (p : Portfolio) : M562 :=
  p.m562 (buildM125 p.core)
theorem buildM563 (p : Portfolio) : M563 :=
  p.m563 (buildM121 p.core) (buildM122 p.core) (buildM333 p.core) (buildM422 p.core) (buildM561 p)
theorem buildM564 (p : Portfolio) : M564 :=
  p.m564 (buildM332 p.core) (buildM422 p.core) (buildM204 p.core) (buildM501 p.core) (buildM514 p.core) (buildM561 p) (buildM562 p) (buildM563 p) (buildM201 p.core)
theorem buildM565 (p : Portfolio) : M565 :=
  p.m565 (buildM556 p) (buildM564 p)
theorem buildM579 (p : Portfolio) : M579 :=
  p.m579 (buildM122 p.core) (buildM351 p.core) (buildM578 p.core)
theorem buildM602 (p : Portfolio) : M602 :=
  p.m602 (buildM601 p.core)
theorem buildM636 (p : Portfolio) : M636 :=
  p.m636
theorem buildM637 (p : Portfolio) : M637 :=
  p.m637
theorem buildM638 (p : Portfolio) : M638 :=
  p.m638
theorem buildM608 (p : Portfolio) : M608 :=
  Sphere.Proofs.verifiedM608 (buildM636 p) (buildM637 p) (buildM638 p)
theorem buildM609 (p : Portfolio) : M609 :=
  p.m609 (buildM608 p) (buildM125 p.core) (buildM130 p.core)
theorem buildM628 (p : Portfolio) : M628 :=
  p.m628
theorem buildM629 (p : Portfolio) : M629 :=
  p.m629 (buildM628 p) (buildM716 p.core) (buildM444 p.core) (buildM320 p.core) (buildM401 p.core)
theorem buildM630 (p : Portfolio) : M630 :=
  p.m630
theorem buildM631 (p : Portfolio) : M631 :=
  p.m631
theorem buildM632 (p : Portfolio) : M632 :=
  p.m632 (buildM628 p) (buildM629 p) (buildM630 p) (buildM631 p)
theorem buildM633 (p : Portfolio) : M633 :=
  p.m633 (buildM602 p)
theorem buildM634 (p : Portfolio) : M634 :=
  p.m634 (buildM633 p)
theorem buildM635 (p : Portfolio) : M635 :=
  p.m635 (buildM628 p) (buildM629 p) (buildM630 p) (buildM631 p) (buildM634 p) (buildM212 p.core) (buildM506 p) (buildM203 p.core)
theorem buildM801 (p : Portfolio) : M801 :=
  p.m801 (buildM201 p.core) (buildM202 p.core)
theorem buildM802 (p : Portfolio) : M802 :=
  p.m802 (buildM801 p) (buildM126 p.core) (buildM201 p.core) (buildM202 p.core)
theorem buildM803 (p : Portfolio) : M803 :=
  p.m803 (buildM121 p.core) (buildM122 p.core) (buildM407 p.core)
theorem buildM804 (p : Portfolio) : M804 :=
  p.m804 (buildM101 p.core)
theorem buildM805 (p : Portfolio) : M805 :=
  p.m805 (buildM101 p.core)
theorem buildM806 (p : Portfolio) : M806 :=
  p.m806
theorem buildM829 (p : Portfolio) : M829 :=
  p.m829 (buildM201 p.core) (buildM202 p.core)
theorem buildM807 (p : Portfolio) : M807 :=
  p.m807 (buildM804 p) (buildM805 p) (buildM806 p) (buildM202 p.core) (buildM829 p)
theorem buildM808 (p : Portfolio) : M808 :=
  p.m808
theorem buildM809 (p : Portfolio) : M809 :=
  p.m809
theorem buildM810 : M810 :=
  Sphere.Proofs.verifiedM810
theorem buildM811 (p : Portfolio) : M811 :=
  p.m811 (buildM101 p.core) (buildM320 p.core)
theorem buildM812 (p : Portfolio) : M812 :=
  p.m812 (buildM811 p)
theorem buildM813 (p : Portfolio) : M813 :=
  p.m813 (buildM811 p)
theorem buildM814 (p : Portfolio) : M814 :=
  p.m814 (buildM811 p) (buildM812 p) (buildM813 p) (buildM403 p) (buildM121 p.core) (buildM122 p.core)
theorem buildM815 (p : Portfolio) : M815 :=
  p.m815 (buildM320 p.core) (buildM811 p) (buildM814 p) (buildM513 p.core) (buildM514 p.core) (buildM110 p.core) (buildM201 p.core) (buildM202 p.core)
theorem buildM816 (p : Portfolio) : M816 :=
  p.m816 (buildM201 p.core) (buildM202 p.core)
theorem buildM817 (p : Portfolio) : M817 :=
  p.m817
theorem buildM818 (p : Portfolio) : M818 :=
  p.m818 (buildM125 p.core) (buildM446 p.core) (buildM201 p.core) (buildM202 p.core)
theorem buildM819 (p : Portfolio) : M819 :=
  p.m819 (buildM818 p) (buildM130 p.core) (buildM446 p.core) (buildM201 p.core)
theorem buildM820 (p : Portfolio) : M820 :=
  p.m820 (buildM121 p.core)
theorem buildM821 (p : Portfolio) : M821 :=
  p.m821 (buildM701 p.core)
theorem buildM822 (p : Portfolio) : M822 :=
  p.m822 (buildM821 p)
theorem buildM823 (p : Portfolio) : M823 :=
  p.m823 (buildM821 p) (buildM822 p)
theorem buildM824 (p : Portfolio) : M824 :=
  p.m824 (buildM821 p) (buildM822 p) (buildM823 p) (buildM201 p.core) (buildM202 p.core) (buildM701 p.core) (buildM403 p)
theorem buildM825 (p : Portfolio) : M825 :=
  p.m825 (buildM821 p) (buildM822 p) (buildM823 p) (buildM202 p.core) (buildM201 p.core) (buildM701 p.core) (buildM403 p)
theorem buildM826 (p : Portfolio) : M826 :=
  p.m826
theorem buildM827 (p : Portfolio) : M827 :=
  p.m827 (buildM701 p.core)
theorem buildM828 (p : Portfolio) : M828 :=
  p.m828 (buildM827 p) (buildM351 p.core) (buildM122 p.core)
theorem buildM851 (p : Portfolio) : M851 :=
  p.m851
theorem buildM852 (p : Portfolio) : M852 :=
  p.m852 (buildM125 p.core) (buildM129 p.core) (buildM130 p.core)
theorem buildM853 (p : Portfolio) : M853 :=
  p.m853
theorem buildM854 (p : Portfolio) : M854 :=
  p.m854 (buildM852 p) (buildM130 p.core)
theorem buildM855 (p : Portfolio) : M855 :=
  p.m855
theorem buildM856 (p : Portfolio) : M856 :=
  p.m856 (buildM852 p) (buildM854 p) (buildM855 p)
theorem buildM857 (p : Portfolio) : M857 :=
  p.m857 (buildM634 p) (buildM852 p) (buildM855 p) (buildM856 p)
theorem buildM858 (p : Portfolio) : M858 :=
  p.m858 (buildM852 p) (buildM854 p) (buildM855 p) (buildM856 p)
theorem buildM859 (p : Portfolio) : M859 :=
  p.m859 (buildM855 p)
theorem buildM860 (p : Portfolio) : M860 :=
  p.m860 (buildM856 p) (buildM857 p) (buildM858 p) (buildM859 p) (buildM852 p) (buildM855 p)
theorem buildM861 (p : Portfolio) : M861 :=
  p.m861 (buildM852 p) (buildM855 p)
theorem buildM862 (p : Portfolio) : M862 :=
  p.m862 (buildM854 p) (buildM855 p)
theorem buildM863 (p : Portfolio) : M863 :=
  p.m863 (buildM634 p) (buildM855 p) (buildM857 p) (buildM862 p) (buildM633 p) (buildM854 p)
theorem buildM864 (p : Portfolio) : M864 :=
  p.m864 (buildM862 p) (buildM863 p) (buildM855 p) (buildM854 p)
theorem buildM865 (p : Portfolio) : M865 :=
  p.m865 (buildM129 p.core)
theorem buildM866 (p : Portfolio) : M866 :=
  p.m866 (buildM855 p) (buildM857 p) (buildM858 p) (buildM860 p) (buildM861 p) (buildM863 p) (buildM864 p) (buildM865 p)
theorem buildM867 (p : Portfolio) : M867 :=
  p.m867 (buildM851 p) (buildM852 p) (buildM854 p) (buildM857 p) (buildM866 p)
theorem buildM868 (p : Portfolio) : M868 :=
  p.m868
theorem buildM869 (p : Portfolio) : M869 :=
  p.m869 (buildM868 p)
theorem buildM870 (p : Portfolio) : M870 :=
  p.m870 (buildM868 p) (buildM869 p)
theorem buildM871 (p : Portfolio) : M871 :=
  p.m871
theorem buildM872 (p : Portfolio) : M872 :=
  p.m872 (buildM602 p) (buildM871 p) (buildM122 p.core)
theorem buildM873 (p : Portfolio) : M873 :=
  p.m873 (buildM871 p) (buildM872 p)
theorem buildM874 (p : Portfolio) : M874 :=
  p.m874 (buildM871 p) (buildM872 p)
theorem buildM875 (p : Portfolio) : M875 :=
  p.m875 (buildM871 p) (buildM872 p) (buildM873 p)
theorem buildM876 (p : Portfolio) : M876 :=
  p.m876 (buildM874 p) (buildM875 p)
theorem buildM881 (p : Portfolio) : M881 :=
  p.m881
theorem buildM882 (p : Portfolio) : M882 :=
  p.m882
theorem buildM883 (p : Portfolio) : M883 :=
  p.m883
theorem buildM884 : M884 :=
  Sphere.Proofs.verifiedM884
theorem buildM885 : M885 :=
  Sphere.Proofs.verifiedM885 (buildM884)
theorem buildM830 (p : Portfolio) : M830 :=
  p.m830 (buildM811 p) (buildM814 p)

theorem main (p : Core) : Theorem11 ∧ Theorem12 ∧ Theorem13 ∧ dimH R8nontrivial = 7 :=
  ⟨buildM901 p, buildM902 p, buildM903 p, buildM904 p⟩

structure Results1 : Prop where
  rM101 : M101
  rM102 : M102
  rM103 : M103
  rM104 : M104
  rM105 : M105
  rM106 : M106
  rM107 : M107
  rM108 : M108
  rM109 : M109
  rM110 : M110
  rM121 : M121
  rM122 : M122
  rM123 : M123
  rM124 : M124
  rM125 : M125
  rM126 : M126
  rM127 : M127
  rM128 : M128
  rM129 : M129
  rM130 : M130
  rM131 : M131
  rM132 : M132
  rM133 : M133
  rM134 : M134
  rM135 : M135
  rM136 : M136
  rM137 : M137
  rM138 : M138
  rM139 : M139
  rM140 : M140
  rM141 : M141
  rM142 : M142
  rM143 : M143
  rM144 : M144
  rM145 : M145
  rM146 : M146
  rM147 : M147
  rM148 : M148
  rM111 : M111
  rM112 : M112
  rM113 : M113
  rM170 : M170
  rM178 : M178
  rM171 : M171
  rM172 : M172
  rM173 : M173
  rM174 : M174
  rM175 : M175
  rM176 : M176
  rM177 : M177
  rM150 : M150
  rM151 : M151
  rM152 : M152
  rM153 : M153
  rM159 : M159
  rM179 : M179
  rM180 : M180
  rM181 : M181
  rM182 : M182
  rM183 : M183
  rM184 : M184
  rM185 : M185
  rM186 : M186
  rM187 : M187
  rM188 : M188
  rM189 : M189
  rM190 : M190
  rM191 : M191
  rM192 : M192
  rM160 : M160
  rM161 : M161
  rM162 : M162
  rM163 : M163
  rM164 : M164
  rM165 : M165
  rM166 : M166
  rM167 : M167
  rM168 : M168
  rM169 : M169
  rM149 : M149
  rM154 : M154
  rM155 : M155
  rM156 : M156
  rM157 : M157
  rM158 : M158

theorem part1 (p : Portfolio) : Results1 where
  rM101 := buildM101 p.core
  rM102 := buildM102 p.core
  rM103 := buildM103 p.core
  rM104 := buildM104 p.core
  rM105 := buildM105 p.core
  rM106 := buildM106 p.core
  rM107 := buildM107 p.core
  rM108 := buildM108 p.core
  rM109 := buildM109 p.core
  rM110 := buildM110 p.core
  rM121 := buildM121 p.core
  rM122 := buildM122 p.core
  rM123 := buildM123 p
  rM124 := buildM124 p.core
  rM125 := buildM125 p.core
  rM126 := buildM126 p.core
  rM127 := buildM127 p.core
  rM128 := buildM128 p.core
  rM129 := buildM129 p.core
  rM130 := buildM130 p.core
  rM131 := buildM131 p
  rM132 := buildM132 p
  rM133 := buildM133 p
  rM134 := buildM134 p
  rM135 := buildM135 p
  rM136 := buildM136 p
  rM137 := buildM137 p
  rM138 := buildM138 p
  rM139 := buildM139 p
  rM140 := buildM140 p
  rM141 := buildM141 p
  rM142 := buildM142 p
  rM143 := buildM143 p
  rM144 := buildM144 p.core
  rM145 := buildM145 p.core
  rM146 := buildM146 p.core
  rM147 := buildM147 p
  rM148 := buildM148 p
  rM111 := buildM111 p
  rM112 := buildM112 p
  rM113 := buildM113 p
  rM170 := buildM170 p.core
  rM178 := buildM178 p.core
  rM171 := buildM171 p.core
  rM172 := buildM172 p.core
  rM173 := buildM173 p.core
  rM174 := buildM174 p.core
  rM175 := buildM175 p.core
  rM176 := buildM176 p.core
  rM177 := buildM177 p.core
  rM150 := buildM150 p.core
  rM151 := buildM151 p.core
  rM152 := buildM152 p.core
  rM153 := buildM153 p.core
  rM159 := buildM159 p.core
  rM179 := buildM179 p.core
  rM180 := buildM180 p.core
  rM181 := buildM181 p.core
  rM182 := buildM182 p.core
  rM183 := buildM183 p.core
  rM184 := buildM184 p.core
  rM185 := buildM185 p.core
  rM186 := buildM186 p.core
  rM187 := buildM187
  rM188 := buildM188 p.core
  rM189 := buildM189 p.core
  rM190 := buildM190 p.core
  rM191 := buildM191 p.core
  rM192 := buildM192 p.core
  rM160 := buildM160 p.core
  rM161 := buildM161 p.core
  rM162 := buildM162 p.core
  rM163 := buildM163 p.core
  rM164 := buildM164 p.core
  rM165 := buildM165 p.core
  rM166 := buildM166 p.core
  rM167 := buildM167 p.core
  rM168 := buildM168 p.core
  rM169 := buildM169 p.core
  rM149 := buildM149 p.core
  rM154 := buildM154 p.core
  rM155 := buildM155 p.core
  rM156 := buildM156 p.core
  rM157 := buildM157 p.core
  rM158 := buildM158 p.core

structure Results2 : Prop where
  rM200 : M200
  rM201 : M201
  rM202 : M202
  rM203 : M203
  rM204 : M204
  rM205 : M205
  rM206 : M206
  rM207 : M207
  rM208 : M208
  rM209 : M209
  rM210 : M210
  rM211 : M211
  rM212 : M212
  rM213 : M213
  rM214 : M214
  rM215 : M215
  rM216 : M216
  rM217 : M217
  rM218 : M218
  rM219 : M219
  rM220 : M220
  rM221 : M221
  rM222 : M222
  rM223 : M223
  rM224 : M224
  rM225 : M225
  rM226 : M226
  rM227 : M227
  rM228 : M228

theorem part2 (p : Portfolio) : Results2 where
  rM200 := buildM200 p.core
  rM201 := buildM201 p.core
  rM202 := buildM202 p.core
  rM203 := buildM203 p.core
  rM204 := buildM204 p.core
  rM205 := buildM205 p.core
  rM206 := buildM206 p.core
  rM207 := buildM207 p.core
  rM208 := buildM208 p.core
  rM209 := buildM209 p.core
  rM210 := buildM210 p.core
  rM211 := buildM211 p.core
  rM212 := buildM212 p.core
  rM213 := buildM213 p
  rM214 := buildM214 p
  rM215 := buildM215 p
  rM216 := buildM216 p
  rM217 := buildM217 p
  rM218 := buildM218 p
  rM219 := buildM219 p
  rM220 := buildM220 p
  rM221 := buildM221 p
  rM222 := buildM222 p
  rM223 := buildM223 p
  rM224 := buildM224 p
  rM225 := buildM225 p
  rM226 := buildM226 p
  rM227 := buildM227 p
  rM228 := buildM228 p

structure Results3 : Prop where
  rM301 : M301
  rM302 : M302
  rM303 : M303
  rM304 : M304
  rM305 : M305
  rM306 : M306
  rM307 : M307
  rM308 : M308
  rM309 : M309
  rM310 : M310
  rM311 : M311
  rM312 : M312
  rM313 : M313
  rM314 : M314
  rM315 : M315
  rM316 : M316
  rM317 : M317
  rM318 : M318
  rM319 : M319
  rM320 : M320
  rM321 : M321
  rM322 : M322
  rM323 : M323
  rM324 : M324
  rM325 : M325
  rM326 : M326
  rM327 : M327
  rM328 : M328
  rM329 : M329
  rM330 : M330
  rM331 : M331
  rM332 : M332
  rM333 : M333
  rM334 : M334
  rM335 : M335
  rM336 : M336
  rM337 : M337
  rM338 : M338
  rM339 : M339
  rM340 : M340
  rM341 : M341
  rM342 : M342
  rM343 : M343
  rM344 : M344
  rM345 : M345
  rM346 : M346
  rM347 : M347
  rM348 : M348
  rM349 : M349
  rM350 : M350
  rM351 : M351
  rM352 : M352
  rM353 : M353
  rM354 : M354
  rM355 : M355
  rM356 : M356

theorem part3 (p : Portfolio) : Results3 where
  rM301 := buildM301 p.core
  rM302 := buildM302 p.core
  rM303 := buildM303 p.core
  rM304 := buildM304 p.core
  rM305 := buildM305 p.core
  rM306 := buildM306 p.core
  rM307 := buildM307 p.core
  rM308 := buildM308 p.core
  rM309 := buildM309 p.core
  rM310 := buildM310 p.core
  rM311 := buildM311 p
  rM312 := buildM312 p
  rM313 := buildM313 p
  rM314 := buildM314 p
  rM315 := buildM315 p
  rM316 := buildM316 p
  rM317 := buildM317 p
  rM318 := buildM318 p
  rM319 := buildM319 p
  rM320 := buildM320 p.core
  rM321 := buildM321 p.core
  rM322 := buildM322 p.core
  rM323 := buildM323 p.core
  rM324 := buildM324 p.core
  rM325 := buildM325 p.core
  rM326 := buildM326 p.core
  rM327 := buildM327 p.core
  rM328 := buildM328 p.core
  rM329 := buildM329 p.core
  rM330 := buildM330 p.core
  rM331 := buildM331 p.core
  rM332 := buildM332 p.core
  rM333 := buildM333 p.core
  rM334 := buildM334 p.core
  rM335 := buildM335 p.core
  rM336 := buildM336 p.core
  rM337 := buildM337 p.core
  rM338 := buildM338 p.core
  rM339 := buildM339 p.core
  rM340 := buildM340 p.core
  rM341 := buildM341 p.core
  rM342 := buildM342 p.core
  rM343 := buildM343 p.core
  rM344 := buildM344 p.core
  rM345 := buildM345 p.core
  rM346 := buildM346 p.core
  rM347 := buildM347 p.core
  rM348 := buildM348 p.core
  rM349 := buildM349 p
  rM350 := buildM350 p.core
  rM351 := buildM351 p.core
  rM352 := buildM352 p.core
  rM353 := buildM353 p.core
  rM354 := buildM354 p.core
  rM355 := buildM355 p.core
  rM356 := buildM356 p.core

structure Results4 : Prop where
  rM401 : M401
  rM402 : M402
  rM403 : M403
  rM404 : M404
  rM405 : M405
  rM406 : M406
  rM407 : M407
  rM408 : M408
  rM409 : M409
  rM410 : M410
  rM411 : M411
  rM412 : M412
  rM413 : M413
  rM414 : M414
  rM415 : M415
  rM416 : M416
  rM417 : M417
  rM418 : M418
  rM419 : M419
  rM420 : M420
  rM421 : M421
  rM422 : M422
  rM423 : M423
  rM424 : M424
  rM425 : M425
  rM426 : M426
  rM427 : M427
  rM428 : M428
  rM429 : M429
  rM430 : M430
  rM431 : M431
  rM432 : M432
  rM433 : M433
  rM434 : M434
  rM435 : M435
  rM436 : M436
  rM437 : M437
  rM438 : M438
  rM439 : M439
  rM440 : M440
  rM441 : M441
  rM442 : M442
  rM443 : M443
  rM444 : M444
  rM445 : M445
  rM446 : M446
  rM447 : M447
  rM448 : M448
  rM449 : M449
  rM450 : M450
  rM451 : M451
  rM452 : M452
  rM453 : M453
  rM454 : M454
  rM455 : M455
  rM456 : M456
  rM457 : M457
  rM458 : M458
  rM459 : M459
  rM460 : M460
  rM461 : M461
  rM462 : M462
  rM463 : M463
  rM464 : M464
  rM465 : M465
  rM466 : M466

theorem part4 (p : Portfolio) : Results4 where
  rM401 := buildM401 p.core
  rM402 := buildM402 p.core
  rM403 := buildM403 p
  rM404 := buildM404 p
  rM405 := buildM405 p.core
  rM406 := buildM406 p.core
  rM407 := buildM407 p.core
  rM408 := buildM408 p.core
  rM409 := buildM409 p.core
  rM410 := buildM410 p.core
  rM411 := buildM411 p.core
  rM412 := buildM412 p.core
  rM413 := buildM413 p.core
  rM414 := buildM414 p.core
  rM415 := buildM415 p.core
  rM416 := buildM416 p.core
  rM417 := buildM417 p.core
  rM418 := buildM418 p.core
  rM419 := buildM419 p.core
  rM420 := buildM420 p.core
  rM421 := buildM421 p.core
  rM422 := buildM422 p.core
  rM423 := buildM423 p.core
  rM424 := buildM424 p
  rM425 := buildM425 p
  rM426 := buildM426 p.core
  rM427 := buildM427 p.core
  rM428 := buildM428 p.core
  rM429 := buildM429 p.core
  rM430 := buildM430 p.core
  rM431 := buildM431 p.core
  rM432 := buildM432 p.core
  rM433 := buildM433 p.core
  rM434 := buildM434 p.core
  rM435 := buildM435 p.core
  rM436 := buildM436 p.core
  rM437 := buildM437 p.core
  rM438 := buildM438 p.core
  rM439 := buildM439 p.core
  rM440 := buildM440 p.core
  rM441 := buildM441 p.core
  rM442 := buildM442 p.core
  rM443 := buildM443 p.core
  rM444 := buildM444 p.core
  rM445 := buildM445 p.core
  rM446 := buildM446 p.core
  rM447 := buildM447 p.core
  rM448 := buildM448 p.core
  rM449 := buildM449 p.core
  rM450 := buildM450 p.core
  rM451 := buildM451 p.core
  rM452 := buildM452 p.core
  rM453 := buildM453 p.core
  rM454 := buildM454 p.core
  rM455 := buildM455 p.core
  rM456 := buildM456 p.core
  rM457 := buildM457 p.core
  rM458 := buildM458 p.core
  rM459 := buildM459 p
  rM460 := buildM460 p
  rM461 := buildM461 p.core
  rM462 := buildM462 p.core
  rM463 := buildM463 p.core
  rM464 := buildM464 p.core
  rM465 := buildM465 p.core
  rM466 := buildM466 p.core

structure Results5 : Prop where
  rM501 : M501
  rM502 : M502
  rM503 : M503
  rM504 : M504
  rM505 : M505
  rM506 : M506
  rM507 : M507
  rM508 : M508
  rM509 : M509
  rM510 : M510
  rM511 : M511
  rM512 : M512
  rM513 : M513
  rM514 : M514
  rM515 : M515
  rM516 : M516
  rM517 : M517
  rM518 : M518
  rM519 : M519
  rM520 : M520
  rM521 : M521
  rM522 : M522
  rM523 : M523
  rM524 : M524
  rM525 : M525
  rM526 : M526
  rM527 : M527
  rM528 : M528
  rM529 : M529
  rM530 : M530
  rM531 : M531
  rM532 : M532
  rM533 : M533
  rM534 : M534
  rM535 : M535
  rM536 : M536
  rM537 : M537
  rM538 : M538
  rM539 : M539
  rM540 : M540
  rM541 : M541
  rM542 : M542
  rM543 : M543
  rM544 : M544
  rM545 : M545
  rM546 : M546
  rM547 : M547
  rM548 : M548
  rM549 : M549
  rM550 : M550
  rM551 : M551
  rM552 : M552
  rM553 : M553
  rM554 : M554
  rM555 : M555
  rM556 : M556
  rM557 : M557
  rM558 : M558
  rM559 : M559
  rM560 : M560
  rM561 : M561
  rM562 : M562
  rM563 : M563
  rM564 : M564
  rM565 : M565
  rM566 : M566
  rM567 : M567
  rM568 : M568
  rM569 : M569
  rM570 : M570
  rM571 : M571
  rM572 : M572
  rM573 : M573
  rM574 : M574
  rM575 : M575
  rM576 : M576
  rM577 : M577
  rM578 : M578
  rM579 : M579
  rM580 : M580
  rM581 : M581
  rM582 : M582
  rM583 : M583
  rM584 : M584
  rM585 : M585
  rM586 : M586
  rM587 : M587
  rM588 : M588
  rM589 : M589
  rM590 : M590
  rM591 : M591
  rM592 : M592
  rM593 : M593
  rM594 : M594
  rM595 : M595

theorem part5 (p : Portfolio) : Results5 where
  rM501 := buildM501 p.core
  rM502 := buildM502 p.core
  rM503 := buildM503 p.core
  rM504 := buildM504 p.core
  rM505 := buildM505 p.core
  rM506 := buildM506 p
  rM507 := buildM507 p.core
  rM508 := buildM508 p.core
  rM509 := buildM509 p.core
  rM510 := buildM510 p.core
  rM511 := buildM511 p.core
  rM512 := buildM512 p.core
  rM513 := buildM513 p.core
  rM514 := buildM514 p.core
  rM515 := buildM515 p
  rM516 := buildM516 p
  rM517 := buildM517 p.core
  rM518 := buildM518 p.core
  rM519 := buildM519 p.core
  rM520 := buildM520 p.core
  rM521 := buildM521 p.core
  rM522 := buildM522 p.core
  rM523 := buildM523 p.core
  rM524 := buildM524 p.core
  rM525 := buildM525 p.core
  rM526 := buildM526 p.core
  rM527 := buildM527 p.core
  rM528 := buildM528 p
  rM529 := buildM529 p.core
  rM530 := buildM530 p.core
  rM531 := buildM531 p.core
  rM532 := buildM532 p.core
  rM533 := buildM533 p.core
  rM534 := buildM534 p.core
  rM535 := buildM535 p.core
  rM536 := buildM536 p.core
  rM537 := buildM537 p.core
  rM538 := buildM538 p.core
  rM539 := buildM539 p.core
  rM540 := buildM540 p.core
  rM541 := buildM541 p.core
  rM542 := buildM542 p.core
  rM543 := buildM543 p.core
  rM544 := buildM544 p.core
  rM545 := buildM545 p
  rM546 := buildM546 p
  rM547 := buildM547 p
  rM548 := buildM548 p
  rM549 := buildM549 p
  rM550 := buildM550 p.core
  rM551 := buildM551 p.core
  rM552 := buildM552 p.core
  rM553 := buildM553 p.core
  rM554 := buildM554 p.core
  rM555 := buildM555 p.core
  rM556 := buildM556 p
  rM557 := buildM557 p
  rM558 := buildM558 p
  rM559 := buildM559 p
  rM560 := buildM560 p
  rM561 := buildM561 p
  rM562 := buildM562 p
  rM563 := buildM563 p
  rM564 := buildM564 p
  rM565 := buildM565 p
  rM566 := buildM566 p.core
  rM567 := buildM567 p.core
  rM568 := buildM568 p.core
  rM569 := buildM569 p.core
  rM570 := buildM570 p.core
  rM571 := buildM571 p.core
  rM572 := buildM572 p.core
  rM573 := buildM573 p.core
  rM574 := buildM574 p.core
  rM575 := buildM575 p.core
  rM576 := buildM576 p.core
  rM577 := buildM577 p.core
  rM578 := buildM578 p.core
  rM579 := buildM579 p
  rM580 := buildM580 p.core
  rM581 := buildM581 p.core
  rM582 := buildM582 p.core
  rM583 := buildM583 p.core
  rM584 := buildM584 p.core
  rM585 := buildM585 p.core
  rM586 := buildM586 p.core
  rM587 := buildM587 p.core
  rM588 := buildM588 p.core
  rM589 := buildM589 p.core
  rM590 := buildM590 p.core
  rM591 := buildM591 p.core
  rM592 := buildM592 p
  rM593 := buildM593 p
  rM594 := buildM594 p
  rM595 := buildM595 p

structure Results6 : Prop where
  rM601 : M601
  rM602 : M602
  rM603 : M603
  rM604 : M604
  rM605 : M605
  rM606 : M606
  rM607 : M607
  rM608 : M608
  rM609 : M609
  rM610 : M610
  rM611 : M611
  rM612 : M612
  rM613 : M613
  rM614 : M614
  rM615 : M615
  rM616 : M616
  rM617 : M617
  rM618 : M618
  rM619 : M619
  rM620 : M620
  rM621 : M621
  rM622 : M622
  rM623 : M623
  rM624 : M624
  rM625 : M625
  rM626 : M626
  rM627 : M627
  rM628 : M628
  rM629 : M629
  rM630 : M630
  rM631 : M631
  rM632 : M632
  rM633 : M633
  rM634 : M634
  rM635 : M635
  rM636 : M636
  rM637 : M637
  rM638 : M638

theorem part6 (p : Portfolio) : Results6 where
  rM601 := buildM601 p.core
  rM602 := buildM602 p
  rM603 := buildM603 p.core
  rM604 := buildM604 p.core
  rM605 := buildM605 p.core
  rM606 := buildM606 p.core
  rM607 := buildM607 p.core
  rM608 := buildM608 p
  rM609 := buildM609 p
  rM610 := buildM610 p.core
  rM611 := buildM611 p.core
  rM612 := buildM612 p.core
  rM613 := buildM613 p.core
  rM614 := buildM614 p.core
  rM615 := buildM615 p.core
  rM616 := buildM616 p.core
  rM617 := buildM617 p.core
  rM618 := buildM618 p.core
  rM619 := buildM619 p.core
  rM620 := buildM620 p.core
  rM621 := buildM621 p.core
  rM622 := buildM622 p.core
  rM623 := buildM623 p.core
  rM624 := buildM624 p.core
  rM625 := buildM625 p.core
  rM626 := buildM626 p.core
  rM627 := buildM627 p.core
  rM628 := buildM628 p
  rM629 := buildM629 p
  rM630 := buildM630 p
  rM631 := buildM631 p
  rM632 := buildM632 p
  rM633 := buildM633 p
  rM634 := buildM634 p
  rM635 := buildM635 p
  rM636 := buildM636 p
  rM637 := buildM637 p
  rM638 := buildM638 p

structure Results7 : Prop where
  rM701 : M701
  rM702 : M702
  rM703 : M703
  rM704 : M704
  rM705 : M705
  rM706 : M706
  rM707 : M707
  rM708 : M708
  rM709 : M709
  rM710 : M710
  rM711 : M711
  rM712 : M712
  rM713 : M713
  rM714 : M714
  rM715 : M715
  rM716 : M716
  rM717 : M717
  rM718 : M718
  rM719 : M719
  rM720 : M720
  rM721 : M721
  rM722 : M722
  rM723 : M723
  rM724 : M724
  rM725 : M725
  rM726 : M726
  rM727 : M727
  rM728 : M728
  rM729 : M729
  rM730 : M730
  rM731 : M731
  rM732 : M732
  rM733 : M733
  rM734 : M734
  rM735 : M735
  rM736 : M736

theorem part7 (p : Portfolio) : Results7 where
  rM701 := buildM701 p.core
  rM702 := buildM702 p.core
  rM703 := buildM703 p.core
  rM704 := buildM704 p.core
  rM705 := buildM705 p.core
  rM706 := buildM706 p.core
  rM707 := buildM707 p.core
  rM708 := buildM708 p.core
  rM709 := buildM709 p.core
  rM710 := buildM710 p.core
  rM711 := buildM711 p.core
  rM712 := buildM712 p.core
  rM713 := buildM713 p.core
  rM714 := buildM714 p.core
  rM715 := buildM715 p.core
  rM716 := buildM716 p.core
  rM717 := buildM717 p.core
  rM718 := buildM718 p.core
  rM719 := buildM719 p.core
  rM720 := buildM720 p.core
  rM721 := buildM721 p.core
  rM722 := buildM722 p.core
  rM723 := buildM723 p.core
  rM724 := buildM724 p.core
  rM725 := buildM725 p.core
  rM726 := buildM726 p.core
  rM727 := buildM727 p.core
  rM728 := buildM728 p.core
  rM729 := buildM729 p.core
  rM730 := buildM730 p.core
  rM731 := buildM731 p.core
  rM732 := buildM732 p.core
  rM733 := buildM733 p.core
  rM734 := buildM734 p.core
  rM735 := buildM735 p.core
  rM736 := buildM736 p.core

structure Results8 : Prop where
  rM801 : M801
  rM802 : M802
  rM803 : M803
  rM804 : M804
  rM805 : M805
  rM806 : M806
  rM807 : M807
  rM808 : M808
  rM809 : M809
  rM810 : M810
  rM811 : M811
  rM812 : M812
  rM813 : M813
  rM814 : M814
  rM815 : M815
  rM816 : M816
  rM817 : M817
  rM818 : M818
  rM819 : M819
  rM820 : M820
  rM821 : M821
  rM822 : M822
  rM823 : M823
  rM824 : M824
  rM825 : M825
  rM826 : M826
  rM827 : M827
  rM828 : M828
  rM851 : M851
  rM852 : M852
  rM853 : M853
  rM854 : M854
  rM855 : M855
  rM856 : M856
  rM857 : M857
  rM858 : M858
  rM859 : M859
  rM860 : M860
  rM861 : M861
  rM862 : M862
  rM863 : M863
  rM864 : M864
  rM865 : M865
  rM866 : M866
  rM867 : M867
  rM868 : M868
  rM869 : M869
  rM870 : M870
  rM871 : M871
  rM872 : M872
  rM873 : M873
  rM874 : M874
  rM875 : M875
  rM876 : M876
  rM881 : M881
  rM882 : M882
  rM883 : M883
  rM884 : M884
  rM885 : M885
  rM829 : M829
  rM830 : M830

theorem part8 (p : Portfolio) : Results8 where
  rM801 := buildM801 p
  rM802 := buildM802 p
  rM803 := buildM803 p
  rM804 := buildM804 p
  rM805 := buildM805 p
  rM806 := buildM806 p
  rM807 := buildM807 p
  rM808 := buildM808 p
  rM809 := buildM809 p
  rM810 := buildM810
  rM811 := buildM811 p
  rM812 := buildM812 p
  rM813 := buildM813 p
  rM814 := buildM814 p
  rM815 := buildM815 p
  rM816 := buildM816 p
  rM817 := buildM817 p
  rM818 := buildM818 p
  rM819 := buildM819 p
  rM820 := buildM820 p
  rM821 := buildM821 p
  rM822 := buildM822 p
  rM823 := buildM823 p
  rM824 := buildM824 p
  rM825 := buildM825 p
  rM826 := buildM826 p
  rM827 := buildM827 p
  rM828 := buildM828 p
  rM851 := buildM851 p
  rM852 := buildM852 p
  rM853 := buildM853 p
  rM854 := buildM854 p
  rM855 := buildM855 p
  rM856 := buildM856 p
  rM857 := buildM857 p
  rM858 := buildM858 p
  rM859 := buildM859 p
  rM860 := buildM860 p
  rM861 := buildM861 p
  rM862 := buildM862 p
  rM863 := buildM863 p
  rM864 := buildM864 p
  rM865 := buildM865 p
  rM866 := buildM866 p
  rM867 := buildM867 p
  rM868 := buildM868 p
  rM869 := buildM869 p
  rM870 := buildM870 p
  rM871 := buildM871 p
  rM872 := buildM872 p
  rM873 := buildM873 p
  rM874 := buildM874 p
  rM875 := buildM875 p
  rM876 := buildM876 p
  rM881 := buildM881 p
  rM882 := buildM882 p
  rM883 := buildM883 p
  rM884 := buildM884
  rM885 := buildM885
  rM829 := buildM829 p
  rM830 := buildM830 p

structure Results9 : Prop where
  rM901 : M901
  rM902 : M902
  rM903 : M903
  rM904 : M904

theorem part9 (p : Portfolio) : Results9 where
  rM901 := buildM901 p.core
  rM902 := buildM902 p.core
  rM903 := buildM903 p.core
  rM904 := buildM904 p.core

structure Results : Prop where
  set1 : Results1
  set2 : Results2
  set3 : Results3
  set4 : Results4
  set5 : Results5
  set6 : Results6
  set7 : Results7
  set8 : Results8
  set9 : Results9

theorem full (p : Portfolio) : Results where
  set1 := part1 p
  set2 := part2 p
  set3 := part3 p
  set4 := part4 p
  set5 := part5 p
  set6 := part6 p
  set7 := part7 p
  set8 := part8 p
  set9 := part9 p

#print axioms Sphere.Tasks.main
#print axioms Sphere.Tasks.full
end Sphere.Tasks
