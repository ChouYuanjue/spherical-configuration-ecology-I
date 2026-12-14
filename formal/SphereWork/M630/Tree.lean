import SphereWork.M630.S00
import SphereWork.M630.S01
import SphereWork.M630.S02
import SphereWork.M630.S03
import SphereWork.M630.S04
import SphereWork.M630.S05
import SphereWork.M630.S06
import SphereWork.M630.S07
import SphereWork.M630.S08
import SphereWork.M630.S09
import SphereWork.M630.S10
import SphereWork.M630.S11
import SphereWork.M630.S12
import SphereWork.M630.S13
import SphereWork.M630.S14
import SphereWork.M630.S15
import SphereWork.M630.S16
import SphereWork.M630.S17
import SphereWork.M630.S18
import SphereWork.M630.S19
import SphereWork.M630.S20
import SphereWork.M630.S21
import SphereWork.M630.S22
import SphereWork.M630.S23
import SphereWork.M630.S24
import SphereWork.M630.S25
import SphereWork.M630.S26
import SphereWork.M630.S27
import SphereWork.M630.S28
import SphereWork.M630.S29
import SphereWork.M630.S30
import SphereWork.M630.S31
import SphereWork.M630.S32
import SphereWork.M630.S33
import SphereWork.M630.S34
import SphereWork.M630.S35
import SphereWork.M630.S36
import SphereWork.M630.S37
import SphereWork.M630.S38
import SphereWork.M630.S39
import SphereWork.M630.S40
import SphereWork.M630.S41
import SphereWork.M630.S42
import SphereWork.M630.S43

namespace Sphere.Work.M630

open Sphere.Tasks

lemma m630_tree_sound {a d g : Fin 3 → ℝ} (hf : Feasible a d g) :
    sevenBudget < trueEnergy a d := by
  have ha0 := inBox_root hf.capA
  rcases inBox_split ha0 0 (-4922858449411) with hL0 | hR0
  · rcases inBox_split hL0 1 (-4922858449411) with hL1 | hR1
    · exact sound_S00 (by dsimp only [box_S00, rootBox, setHi, setLo, bl_val, bh_val] at hL1; exact hL1) hf
    · rcases inBox_split hR1 2 (-4922858449411) with hL2 | hR2
      · exact sound_S01 (by dsimp only [box_S01, rootBox, setHi, setLo, bl_val, bh_val] at hL2; exact hL2) hf
      · rcases inBox_split hR2 1 (-508687777682) with hL3 | hR3
        · exact sound_S02 (by dsimp only [box_S02, rootBox, setHi, setLo, bl_val, bh_val] at hL3; exact hL3) hf
        · rcases inBox_split hR3 2 (-508687777682) with hL4 | hR4
          · exact sound_S03 (by dsimp only [box_S03, rootBox, setHi, setLo, bl_val, bh_val] at hL4; exact hL4) hf
          · rcases inBox_split hR4 0 (-9337029121140) with hL5 | hR5
            · rcases inBox_split hL5 1 1698397558182 with hL6 | hR6
              · exact sound_S04 (by dsimp only [box_S04, rootBox, setHi, setLo, bl_val, bh_val] at hL6; exact hL6) hf
              · rcases inBox_split hR6 2 1698397558182 with hL7 | hR7
                · exact sound_S05 (by dsimp only [box_S05, rootBox, setHi, setLo, bl_val, bh_val] at hL7; exact hL7) hf
                · rcases inBox_split hR7 0 (-11544114457004) with hL8 | hR8
                  · rcases inBox_split hL8 1 2801940226114 with hL9 | hR9
                    · exact sound_S06 (by dsimp only [box_S06, rootBox, setHi, setLo, bl_val, bh_val] at hL9; exact hL9) hf
                    · rcases inBox_split hR9 2 2801940226114 with hL10 | hR10
                      · exact sound_S07 (by dsimp only [box_S07, rootBox, setHi, setLo, bl_val, bh_val] at hL10; exact hL10) hf
                      · rcases inBox_split hR10 0 (-12647657124936) with hL11 | hR11
                        · rcases inBox_split hL11 1 3353711560080 with hL12 | hR12
                          · exact sound_S08 (by dsimp only [box_S08, rootBox, setHi, setLo, bl_val, bh_val] at hL12; exact hL12) hf
                          · rcases inBox_split hR12 2 3353711560080 with hL13 | hR13
                            · exact sound_S09 (by dsimp only [box_S09, rootBox, setHi, setLo, bl_val, bh_val] at hL13; exact hL13) hf
                            · rcases inBox_split hR13 0 (-13199428458902) with hL14 | hR14
                              · rcases inBox_split hL14 1 3629597227063 with hL15 | hR15
                                · rcases inBox_split hL15 2 3629597227063 with hL16 | hR16
                                  · exact sound_S10 (by dsimp only [box_S10, rootBox, setHi, setLo, bl_val, bh_val] at hL16; exact hL16) hf
                                  · rcases inBox_split hR16 0 (-13475314125885) with hL17 | hR17
                                    · rcases inBox_split hL17 2 3767540060555 with hL18 | hR18
                                      · exact sound_S11 (by dsimp only [box_S11, rootBox, setHi, setLo, bl_val, bh_val] at hL18; exact hL18) hf
                                      · rcases inBox_split hR18 0 (-13613256959377) with hL19 | hR19
                                        · rcases inBox_split hL19 1 3491654393571 with hL20 | hR20
                                          · exact sound_S12 (by dsimp only [box_S12, rootBox, setHi, setLo, bl_val, bh_val] at hL20; exact hL20) hf
                                          · rcases inBox_split hR20 1 3560625810317 with hL21 | hR21
                                            · exact sound_S13 (by dsimp only [box_S13, rootBox, setHi, setLo, bl_val, bh_val] at hL21; exact hL21) hf
                                            · rcases inBox_split hR21 2 3836511477301 with hL22 | hR22
                                              · exact sound_S14 (by dsimp only [box_S14, rootBox, setHi, setLo, bl_val, bh_val] at hL22; exact hL22) hf
                                              · rcases inBox_split hR22 0 (-13682228376123) with hL23 | hR23
                                                · rcases inBox_split hL23 1 3595111518690 with hL24 | hR24
                                                  · exact sound_S15 (by dsimp only [box_S15, rootBox, setHi, setLo, bl_val, bh_val] at hL24; exact hL24) hf
                                                  · rcases inBox_split hR24 2 3870997185674 with hL25 | hR25
                                                    · exact sound_S16 (by dsimp only [box_S16, rootBox, setHi, setLo, bl_val, bh_val] at hL25; exact hL25) hf
                                                    · rcases inBox_split hR25 0 (-13716714084496) with hL26 | hR26
                                                      · rcases inBox_split hL26 1 3612354372876 with hL27 | hR27
                                                        · exact sound_S17 (by dsimp only [box_S17, rootBox, setHi, setLo, bl_val, bh_val] at hL27; exact hL27) hf
                                                        · rcases inBox_split hR27 2 3888240039860 with hL28 | hR28
                                                          · exact sound_S18 (by dsimp only [box_S18, rootBox, setHi, setLo, bl_val, bh_val] at hL28; exact hL28) hf
                                                          · exact sound_S19 (by dsimp only [box_S19, rootBox, setHi, setLo, bl_val, bh_val] at hR28; exact hR28) hf
                                                      · exact sound_S20 (by dsimp only [box_S20, rootBox, setHi, setLo, bl_val, bh_val] at hR26; exact hR26) hf
                                                · exact sound_S21 (by dsimp only [box_S21, rootBox, setHi, setLo, bl_val, bh_val] at hR23; exact hR23) hf
                                        · exact sound_S22 (by dsimp only [box_S22, rootBox, setHi, setLo, bl_val, bh_val] at hR19; exact hR19) hf
                                    · exact sound_S23 (by dsimp only [box_S23, rootBox, setHi, setLo, bl_val, bh_val] at hR17; exact hR17) hf
                                · rcases inBox_split hR15 2 3629597227063 with hL16 | hR16
                                  · exact sound_S24 (by dsimp only [box_S24, rootBox, setHi, setLo, bl_val, bh_val] at hL16; exact hL16) hf
                                  · rcases inBox_split hR16 0 (-13475314125885) with hL17 | hR17
                                    · rcases inBox_split hL17 1 3767540060555 with hL18 | hR18
                                      · rcases inBox_split hL18 2 3767540060555 with hL19 | hR19
                                        · exact sound_S25 (by dsimp only [box_S25, rootBox, setHi, setLo, bl_val, bh_val] at hL19; exact hL19) hf
                                        · rcases inBox_split hR19 0 (-13613256959377) with hL20 | hR20
                                          · rcases inBox_split hL20 1 3698568643809 with hL21 | hR21
                                            · rcases inBox_split hL21 2 3836511477301 with hL22 | hR22
                                              · exact sound_S26 (by dsimp only [box_S26, rootBox, setHi, setLo, bl_val, bh_val] at hL22; exact hL22) hf
                                              · rcases inBox_split hR22 0 (-13682228376123) with hL23 | hR23
                                                · rcases inBox_split hL23 1 3664082935436 with hL24 | hR24
                                                  · rcases inBox_split hL24 2 3870997185674 with hL25 | hR25
                                                    · exact sound_S27 (by dsimp only [box_S27, rootBox, setHi, setLo, bl_val, bh_val] at hL25; exact hL25) hf
                                                    · exact sound_S28 (by dsimp only [box_S28, rootBox, setHi, setLo, bl_val, bh_val] at hR25; exact hR25) hf
                                                  · exact sound_S29 (by dsimp only [box_S29, rootBox, setHi, setLo, bl_val, bh_val] at hR24; exact hR24) hf
                                                · exact sound_S30 (by dsimp only [box_S30, rootBox, setHi, setLo, bl_val, bh_val] at hR23; exact hR23) hf
                                            · rcases inBox_split hR21 2 3836511477301 with hL22 | hR22
                                              · rcases inBox_split hL22 0 (-13682228376123) with hL23 | hR23
                                                · rcases inBox_split hL23 1 3733054352182 with hL24 | hR24
                                                  · rcases inBox_split hL24 2 3802025768928 with hL25 | hR25
                                                    · exact sound_S31 (by dsimp only [box_S31, rootBox, setHi, setLo, bl_val, bh_val] at hL25; exact hL25) hf
                                                    · exact sound_S32 (by dsimp only [box_S32, rootBox, setHi, setLo, bl_val, bh_val] at hR25; exact hR25) hf
                                                  · exact sound_S33 (by dsimp only [box_S33, rootBox, setHi, setLo, bl_val, bh_val] at hR24; exact hR24) hf
                                                · exact sound_S34 (by dsimp only [box_S34, rootBox, setHi, setLo, bl_val, bh_val] at hR23; exact hR23) hf
                                              · exact sound_S35 (by dsimp only [box_S35, rootBox, setHi, setLo, bl_val, bh_val] at hR22; exact hR22) hf
                                          · exact sound_S36 (by dsimp only [box_S36, rootBox, setHi, setLo, bl_val, bh_val] at hR20; exact hR20) hf
                                      · exact sound_S37 (by dsimp only [box_S37, rootBox, setHi, setLo, bl_val, bh_val] at hR18; exact hR18) hf
                                    · exact sound_S38 (by dsimp only [box_S38, rootBox, setHi, setLo, bl_val, bh_val] at hR17; exact hR17) hf
                              · exact sound_S39 (by dsimp only [box_S39, rootBox, setHi, setLo, bl_val, bh_val] at hR14; exact hR14) hf
                        · exact sound_S40 (by dsimp only [box_S40, rootBox, setHi, setLo, bl_val, bh_val] at hR11; exact hR11) hf
                  · exact sound_S41 (by dsimp only [box_S41, rootBox, setHi, setLo, bl_val, bh_val] at hR8; exact hR8) hf
            · exact sound_S42 (by dsimp only [box_S42, rootBox, setHi, setLo, bl_val, bh_val] at hR5; exact hR5) hf
  · exact sound_S43 (by dsimp only [box_S43, rootBox, setHi, setLo, bl_val, bh_val] at hR0; exact hR0) hf

end Sphere.Work.M630
