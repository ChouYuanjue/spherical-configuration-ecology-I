import SphereWork.M536.ExpIV
import SphereWork.M536.Series

namespace Sphere.Work.M536

def d2IV : IV := ivSqrtNat 2

def qd2IV (c0 c1 : ℤ × ℕ) : IV :=
  ivAdd (ivRat c0.1 c0.2) (ivMul (ivRat c1.1 c1.2) d2IV)

def g0IV_0 : IV := qd2IV (-1, 7) (2, 7)
def g0IV_1 : IV := qd2IV (-9, 7) (4, 7)
def g0IV_2 : IV := qd2IV (3, 7) (-6, 7)
def e1IV : IV := ivSub g0IV_0 g0IV_1
def e2IV : IV := ivSub g0IV_0 g0IV_2

def a_1_0 : IV := qd2IV (20, 7) (16, 7)
def a_0_0 : IV := qd2IV (-10, 1) (-8, 1)
def a_1_1 : IV := qd2IV (-32, 7) (64, 7)
def a_0_1 : IV := qd2IV (16, 1) (0, 1)
def a_1_2 : IV := qd2IV (-44, 7) (32, 7)
def a_0_2 : IV := qd2IV (-6, 1) (8, 1)

def s_1_0 : IV := qd2IV (16, 1) (0, 1)
def s_0_0 : IV := qd2IV (-32, 1) (-8, 1)
def s_1_1 : IV := qd2IV (192, 1) (-128, 1)
def s_0_1 : IV := qd2IV (-160, 1) (128, 1)
def s_1_2 : IV := qd2IV (144, 1) (-96, 1)
def s_0_2 : IV := qd2IV (192, 1) (-120, 1)

def expArgOk (I : IV) : Bool := decide (-32 * S_val ≤ I.1 ∧ I.2 ≤ 32 * S_val)

def alphaEvalIV (I : IV) : IV :=
  let t0 := ivAdd (ivMul a_1_0 I) a_0_0
  let t1 := ivMul (ivAdd (ivMul a_1_1 I) a_0_1) (ivExp (ivNeg (ivMul e1IV I)))
  let t2 := ivMul (ivAdd (ivMul a_1_2 I) a_0_2) (ivExp (ivNeg (ivMul e2IV I)))
  ivAdd (ivAdd t0 t1) t2

def alphaDerivEvalIV (I : IV) : IV :=
  let t1 := ivMul (ivSub a_1_1 (ivMul e1IV (ivAdd (ivMul a_1_1 I) a_0_1))) (ivExp (ivNeg (ivMul e1IV I)))
  let t2 := ivMul (ivSub a_1_2 (ivMul e2IV (ivAdd (ivMul a_1_2 I) a_0_2))) (ivExp (ivNeg (ivMul e2IV I)))
  ivAdd (ivAdd a_1_0 t1) t2

def sigmaEvalIV (I : IV) : IV :=
  let t0 := ivAdd (ivMul s_1_0 I) s_0_0
  let t1 := ivMul (ivAdd (ivMul s_1_1 I) s_0_1) (ivExp (ivNeg (ivMul e1IV I)))
  let t2 := ivMul (ivAdd (ivMul s_1_2 I) s_0_2) (ivExp (ivNeg (ivMul e2IV I)))
  ivAdd (ivAdd t0 t1) t2

def sigmaDerivEvalIV (I : IV) : IV :=
  let t1 := ivMul (ivSub s_1_1 (ivMul e1IV (ivAdd (ivMul s_1_1 I) s_0_1))) (ivExp (ivNeg (ivMul e1IV I)))
  let t2 := ivMul (ivSub s_1_2 (ivMul e2IV (ivAdd (ivMul s_1_2 I) s_0_2))) (ivExp (ivNeg (ivMul e2IV I)))
  ivAdd (ivAdd s_1_0 t1) t2

def checkList (f : IV → IV) (wantPos : Bool) (cur targetHi : ℤ) : List (ℤ × ℤ) → Bool
  | [] => false
  | (a, b) :: [] =>
    let v := f (a, b)
    let sgn := if wantPos then decide (0 < v.1) else decide (v.2 < 0)
    decide (a ≤ cur ∧ targetHi ≤ b) && sgn &&
    expArgOk (ivNeg (ivMul e1IV (a, b))) && expArgOk (ivNeg (ivMul e2IV (a, b)))
  | (a, b) :: rest =>
    let v := f (a, b)
    let sgn := if wantPos then decide (0 < v.1) else decide (v.2 < 0)
    decide (a ≤ cur) && sgn &&
    expArgOk (ivNeg (ivMul e1IV (a, b))) && expArgOk (ivNeg (ivMul e2IV (a, b))) &&
    checkList f wantPos b targetHi rest

def sNegList : List (ℤ × ℤ) := [(43980465111, 47039475251), (47039475251, 50098485392), (50098485392, 53157495532), (53157495532, 56216505673), (56216505673, 59275515813), (59275515813, 62334525954), (62334525954, 68452546236), (68452546236, 74570566517), (74570566517, 80688586799), (80688586799, 86806607080), (86806607080, 92924627362), (92924627362, 99042647643), (99042647643, 105160667924), (105160667924, 111278688205), (111278688205, 117396708487), (117396708487, 123514728768), (123514728768, 129632749050), (129632749050, 141868789613), (141868789613, 154104830175), (154104830175, 166340870738), (166340870738, 178576911301), (178576911301, 190812951864), (190812951864, 203048992426), (203048992426, 215285032989), (215285032989, 227521073552), (227521073552, 239757114115), (239757114115, 264229195240), (264229195240, 288701276366), (288701276366, 313173357491), (313173357491, 337645438617), (337645438617, 362117519742), (362117519742, 386589600868), (386589600868, 411061681993), (411061681993, 435533763119), (435533763119, 460005844244), (460005844244, 484477925370), (484477925370, 533422087621), (533422087621, 582366249872), (582366249872, 631310412123), (631310412123, 680254574374), (680254574374, 729198736625), (729198736625, 778142898876), (778142898876, 827087061127), (827087061127, 876031223378), (876031223378, 924975385629), (924975385629, 973919547880), (973919547880, 1022863710131), (1022863710131, 1120752034633), (1120752034633, 1218640359135), (1218640359135, 1316528683637), (1316528683637, 1414417008139), (1414417008139, 1512305332641), (1512305332641, 1610193657143), (1610193657143, 1708081981645), (1708081981645, 1805970306147), (1805970306147, 1903858630649), (1903858630649, 2001746955151), (2001746955151, 2099635279653), (2099635279653, 2197523604155), (2197523604155, 2393300253159), (2393300253159, 2589076902163), (2589076902163, 2784853551167), (2784853551167, 2980630200171), (2980630200171, 3176406849175), (3176406849175, 3372183498179), (3372183498179, 3567960147183), (3567960147183, 3763736796187), (3763736796187, 3959513445191), (3959513445191, 4155290094195), (4155290094195, 4351066743199), (4351066743199, 4546843392203), (4546843392203, 4742620041207), (4742620041207, 4938396690211), (4938396690211, 5036285014713), (5036285014713, 5134173339215), (5134173339215, 5232061663717), (5232061663717, 5329949988219), (5329949988219, 5427838312721), (5427838312721, 5525726637223), (5525726637223, 5623614961725), (5623614961725, 5721503286227), (5721503286227, 5819391610729), (5819391610729, 5868335772980), (5868335772980, 5917279935231), (5917279935231, 5966224097482), (5966224097482, 6015168259733), (6015168259733, 6064112421984), (6064112421984, 6088584503109), (6088584503109, 6113056584235), (6113056584235, 6137528665360), (6137528665360, 6162000746486), (6162000746486, 6186472827611), (6186472827611, 6198708868174), (6198708868174, 6210944908737), (6210944908737, 6223180949299), (6223180949299, 6235416989862), (6235416989862, 6247653030425), (6247653030425, 6253771050706), (6253771050706, 6259889070988), (6259889070988, 6266007091269), (6266007091269, 6272125111551), (6272125111551, 6278243131832), (6278243131832, 6281302141973), (6281302141973, 6284361152114), (6284361152114, 6287420162254), (6287420162254, 6290479172395), (6290479172395, 6293538182536), (6293538182536, 6295067687606), (6295067687606, 6296597192677), (6296597192677, 6298126697747), (6298126697747, 6299656202817), (6299656202817, 6301185707887), (6301185707887, 6301950460422), (6301950460422, 6302715212958), (6302715212958, 6303479965493), (6303479965493, 6304244718028), (6304244718028, 6305009470563), (6305009470563, 6305391846831), (6305391846831, 6305774223099), (6305774223099, 6306156599366), (6306156599366, 6306538975634), (6306538975634, 6306921351901), (6306921351901, 6307112540035), (6307112540035, 6307303728169), (6307303728169, 6307494916302), (6307494916302, 6307686104436), (6307686104436, 6307877292570), (6307877292570, 6307972886637), (6307972886637, 6308068480704), (6308068480704, 6308164074771), (6308164074771, 6308259668838), (6308259668838, 6308355262905), (6308355262905, 6308403059938), (6308403059938, 6308450856972), (6308450856972, 6308498654005), (6308498654005, 6308546451039), (6308546451039, 6308594248072), (6308594248072, 6308618146589), (6308618146589, 6308642045106), (6308642045106, 6308665943622), (6308665943622, 6308689842139), (6308689842139, 6308713740656), (6308713740656, 6308725689914), (6308725689914, 6308737639173), (6308737639173, 6308749588431), (6308749588431, 6308761537689), (6308761537689, 6308773486947), (6308773486947, 6308779461576), (6308779461576, 6308785436206), (6308785436206, 6308791410835), (6308791410835, 6308797385464), (6308797385464, 6308803360093), (6308803360093, 6308806347408), (6308806347408, 6308809334723), (6308809334723, 6308812322037), (6308812322037, 6308815309352), (6308815309352, 6308818296666), (6308818296666, 6308819790323), (6308819790323, 6308821283981), (6308821283981, 6308822777638), (6308822777638, 6308824271295), (6308824271295, 6308825764952), (6308825764952, 6308827258610), (6308827258610, 6308828005438), (6308828005438, 6308828752267), (6308828752267, 6308829499096), (6308829499096, 6308830245925), (6308830245925, 6308830619339), (6308830619339, 6308830992753), (6308830992753, 6308831366167), (6308831366167, 6308831739582), (6308831739582, 6308831926289), (6308831926289, 6308832112996), (6308832112996, 6308832299703), (6308832299703, 6308832486411), (6308832486411, 6308832673118), (6308832673118, 6308832766471), (6308832766471, 6308832859825), (6308832859825, 6308832953178), (6308832953178, 6308833046532), (6308833046532, 6308833139886), (6308833139886, 6308833186563), (6308833186563, 6308833233240)]
def sPosList : List (ℤ × ℤ) := [(6308834112848, 6308834220417), (6308834220417, 6308834327987), (6308834327987, 6308834435557), (6308834435557, 6308834543127), (6308834543127, 6308834758266), (6308834758266, 6308834973406), (6308834973406, 6308835188545), (6308835188545, 6308835403685), (6308835403685, 6308835833964), (6308835833964, 6308836264243), (6308836264243, 6308836694522), (6308836694522, 6308837124801), (6308837124801, 6308837555080), (6308837555080, 6308838415638), (6308838415638, 6308839276196), (6308839276196, 6308840136754), (6308840136754, 6308840997312), (6308840997312, 6308842718428), (6308842718428, 6308844439544), (6308844439544, 6308846160660), (6308846160660, 6308847881777), (6308847881777, 6308851324009), (6308851324009, 6308854766241), (6308854766241, 6308858208473), (6308858208473, 6308861650706), (6308861650706, 6308865092938), (6308865092938, 6308868535170), (6308868535170, 6308875419635), (6308875419635, 6308882304100), (6308882304100, 6308889188565), (6308889188565, 6308896073029), (6308896073029, 6308902957494), (6308902957494, 6308916726424), (6308916726424, 6308930495353), (6308930495353, 6308944264283), (6308944264283, 6308958033212), (6308958033212, 6308971802142), (6308971802142, 6308999340001), (6308999340001, 6309026877860), (6309026877860, 6309054415719), (6309054415719, 6309081953578), (6309081953578, 6309109491437), (6309109491437, 6309164567155), (6309164567155, 6309219642873), (6309219642873, 6309274718591), (6309274718591, 6309329794308), (6309329794308, 6309384870026), (6309384870026, 6309495021462), (6309495021462, 6309605172898), (6309605172898, 6309715324334), (6309715324334, 6309825475769), (6309825475769, 6309935627205), (6309935627205, 6310155930077), (6310155930077, 6310376232948), (6310376232948, 6310596535820), (6310596535820, 6310816838691), (6310816838691, 6311037141563), (6311037141563, 6311477747306), (6311477747306, 6311918353049), (6311918353049, 6312358958792), (6312358958792, 6312799564535), (6312799564535, 6313240170278), (6313240170278, 6314121381764), (6314121381764, 6315002593250), (6315002593250, 6315883804736), (6315883804736, 6316765016222), (6316765016222, 6317646227708), (6317646227708, 6319408650680), (6319408650680, 6321171073652), (6321171073652, 6322933496625), (6322933496625, 6324695919597), (6324695919597, 6326458342569), (6326458342569, 6329983188513), (6329983188513, 6333508034457), (6333508034457, 6337032880402), (6337032880402, 6340557726346), (6340557726346, 6344082572290), (6344082572290, 6351132264179), (6351132264179, 6358181956068), (6358181956068, 6365231647957), (6365231647957, 6372281339845), (6372281339845, 6379331031734), (6379331031734, 6393430415511), (6393430415511, 6407529799288), (6407529799288, 6421629183066), (6421629183066, 6449827950620), (6449827950620, 6478026718175), (6478026718175, 6506225485730), (6506225485730, 6534424253285), (6534424253285, 6590821788394), (6590821788394, 6647219323503), (6647219323503, 6703616858612), (6703616858612, 6760014393722), (6760014393722, 6872809463940), (6872809463940, 6985604534159), (6985604534159, 7098399604378), (7098399604378, 7211194674597), (7211194674597, 7436784815034), (7436784815034, 7662374955472), (7662374955472, 8113555236347), (8113555236347, 8564735517221), (8564735517221, 9015915798096), (9015915798096, 9918276359846), (9918276359846, 11722997483345), (11722997483345, 13527718606844), (13527718606844, 20746603100840), (20746603100840, 35184372088832)]
def aNegList : List (ℤ × ℤ) := [(43980465111, 49203540479), (49203540479, 54426615848), (54426615848, 59649691217), (59649691217, 64872766586), (64872766586, 75318917324), (75318917324, 85765068062), (85765068062, 96211218799), (96211218799, 106657369537), (106657369537, 117103520275), (117103520275, 127549671013), (127549671013, 148441972488), (148441972488, 169334273964), (169334273964, 190226575440), (190226575440, 211118876916), (211118876916, 232011178391), (232011178391, 252903479867), (252903479867, 294688082819), (294688082819, 336472685770), (336472685770, 378257288722), (378257288722, 420041891673), (420041891673, 461826494624), (461826494624, 545395700527), (545395700527, 628964906430), (628964906430, 712534112333), (712534112333, 796103318235), (796103318235, 879672524138), (879672524138, 963241730041), (963241730041, 1046810935944), (1046810935944, 1213949347750), (1213949347750, 1381087759556), (1381087759556, 1548226171361), (1548226171361, 1715364583167), (1715364583167, 1882502994973), (1882502994973, 2049641406779), (2049641406779, 2383918230390), (2383918230390, 2718195054002), (2718195054002, 3052471877613), (3052471877613, 3386748701224), (3386748701224, 3721025524835), (3721025524835, 4055302348447), (4055302348447, 4723855995670), (4723855995670, 5392409642893), (5392409642893, 6060963290115), (6060963290115, 6729516937338), (6729516937338, 7398070584561), (7398070584561, 8066624231784), (8066624231784, 8400901055395), (8400901055395, 8735177879006), (8735177879006, 9069454702617), (9069454702617, 9403731526229), (9403731526229, 9738008349840), (9738008349840, 9905146761646), (9905146761646, 10072285173452), (10072285173452, 10239423585257), (10239423585257, 10322992791160), (10322992791160, 10406561997063), (10406561997063, 10490131202966), (10490131202966, 10531915805917), (10531915805917, 10573700408869), (10573700408869, 10615485011820), (10615485011820, 10657269614772), (10657269614772, 10678161916247), (10678161916247, 10699054217723), (10699054217723, 10709500368461), (10709500368461, 10719946519199), (10719946519199, 10725169594568), (10725169594568, 10730392669937), (10730392669937, 10733004207621), (10733004207621, 10735615745306), (10735615745306, 10736921514148), (10736921514148, 10738227282990), (10738227282990, 10738880167411), (10738880167411, 10739533051832), (10739533051832, 10739859494042), (10739859494042, 10740185936253), (10740185936253, 10740349157358), (10740349157358, 10740512378464), (10740512378464, 10740593989016), (10740593989016, 10740675599569), (10740675599569, 10740716404845), (10740716404845, 10740757210122), (10740757210122, 10740777612760), (10740777612760, 10740798015398), (10740798015398, 10740808216717), (10740808216717, 10740818418036), (10740818418036, 10740823518695), (10740823518695, 10740828619355), (10740828619355, 10740831169685), (10740831169685, 10740833720015), (10740833720015, 10740834995180), (10740834995180, 10740836270345), (10740836270345, 10740836907927), (10740836907927, 10740837545510), (10740837545510, 10740837864301), (10740837864301, 10740838183092), (10740838183092, 10740838501883), (10740838501883, 10740838661279), (10740838661279, 10740838820675)]
def aPosList : List (ℤ × ℤ) := [(10740839700283, 10740839882401), (10740839882401, 10740840064520), (10740840064520, 10740840428757), (10740840428757, 10740840792994), (10740840792994, 10740841157231), (10740841157231, 10740841885705), (10740841885705, 10740842614179), (10740842614179, 10740844071127), (10740844071127, 10740845528075), (10740845528075, 10740848441971), (10740848441971, 10740851355867), (10740851355867, 10740857183659), (10740857183659, 10740863011452), (10740863011452, 10740874667036), (10740874667036, 10740886322621), (10740886322621, 10740909633790), (10740909633790, 10740932944959), (10740932944959, 10740979567297), (10740979567297, 10741026189635), (10741026189635, 10741119434311), (10741119434311, 10741212678987), (10741212678987, 10741399168339), (10741399168339, 10741585657692), (10741585657692, 10741958636396), (10741958636396, 10742331615101), (10742331615101, 10743077572510), (10743077572510, 10743823529920), (10743823529920, 10745315444738), (10745315444738, 10746807359557), (10746807359557, 10749791189194), (10749791189194, 10752775018832), (10752775018832, 10758742678106), (10758742678106, 10764710337381), (10764710337381, 10776645655930), (10776645655930, 10788580974479), (10788580974479, 10812451611577), (10812451611577, 10836322248675), (10836322248675, 10884063522871), (10884063522871, 10931804797068), (10931804797068, 11027287345461), (11027287345461, 11122769893854), (11122769893854, 11313734990639), (11313734990639, 11504700087425), (11504700087425, 11886630280996), (11886630280996, 12268560474567), (12268560474567, 13032420861709), (13032420861709, 13796281248851), (13796281248851, 16851722797420), (16851722797420, 22962605894557), (22962605894557, 35184372088832)]

theorem sNeg_ok : checkList sigmaEvalIV false 43980465111 6308833233240 sNegList = true := by decide +kernel
theorem sPos_ok : checkList sigmaEvalIV true 6308834112848 (8 * S_val) sPosList = true := by decide +kernel
theorem aNeg_ok : checkList alphaEvalIV false 43980465111 10740838820675 aNegList = true := by decide +kernel
theorem aPos_ok : checkList alphaEvalIV true 10740839700283 (8 * S_val) aPosList = true := by decide +kernel

theorem sDeriv0_ok : ((sigmaDerivEvalIV (0, 43980465112)).2 < 0 ∧
    expArgOk (ivNeg (ivMul e1IV (0, 43980465112))) = true ∧
    expArgOk (ivNeg (ivMul e2IV (0, 43980465112))) = true) := by decide +kernel
theorem aDeriv0_ok : ((alphaDerivEvalIV (0, 43980465112)).2 < 0 ∧
    expArgOk (ivNeg (ivMul e1IV (0, 43980465112))) = true ∧
    expArgOk (ivNeg (ivMul e2IV (0, 43980465112))) = true) := by decide +kernel
theorem sDerivWin_ok : (0 < (sigmaDerivEvalIV (6308833233239, 6308834112849)).1 ∧
    expArgOk (ivNeg (ivMul e1IV (6308833233239, 6308834112849))) = true ∧
    expArgOk (ivNeg (ivMul e2IV (6308833233239, 6308834112849))) = true) := by decide +kernel
theorem aDerivWin_ok : (0 < (alphaDerivEvalIV (10740838820674, 10740839700284)).1 ∧
    expArgOk (ivNeg (ivMul e1IV (10740838820674, 10740839700284))) = true ∧
    expArgOk (ivNeg (ivMul e2IV (10740838820674, 10740839700284))) = true) := by decide +kernel

private lemma inIV_d2 : InIV d2IV (Real.sqrt 2) := inIV_ivSqrtNat 2

private lemma inIV_qd2 {c0 c1 : ℤ × ℕ} (h0 : 0 < c0.2) (h1 : 0 < c1.2) :
    InIV (qd2IV c0 c1) ((c0.1 : ℝ) / c0.2 + (c1.1 : ℝ) / c1.2 * Real.sqrt 2) := by
  unfold qd2IV
  exact inIV_ivAdd (inIV_ivRat (p := c0.1) h0) (inIV_ivMul (inIV_ivRat (p := c1.1) h1) inIV_d2)

private lemma inIV_qd2_exact {c0 c1 : ℤ × ℕ} {val : ℝ} (h0 : 0 < c0.2) (h1 : 0 < c1.2)
    (heq : (c0.1 : ℝ) / c0.2 + (c1.1 : ℝ) / c1.2 * Real.sqrt 2 = val) :
    InIV (qd2IV c0 c1) val := heq ▸ inIV_qd2 h0 h1

private lemma inIV_a10 : InIV a_1_0 ((20 / 7 : ℝ) + (16 / 7 : ℝ) * Real.sqrt 2) :=
  inIV_qd2_exact (by norm_num) (by norm_num) (by norm_num)
private lemma inIV_a00 : InIV a_0_0 ((-10 : ℝ) + (-8 : ℝ) * Real.sqrt 2) :=
  inIV_qd2_exact (by norm_num) (by norm_num) (by norm_num)
private lemma inIV_a11 : InIV a_1_1 ((-32 / 7 : ℝ) + (64 / 7 : ℝ) * Real.sqrt 2) :=
  inIV_qd2_exact (by norm_num) (by norm_num) (by norm_num)
private lemma inIV_a01 : InIV a_0_1 (16 : ℝ) :=
  inIV_qd2_exact (by norm_num) (by norm_num) (by norm_num)
private lemma inIV_a12 : InIV a_1_2 ((-44 / 7 : ℝ) + (32 / 7 : ℝ) * Real.sqrt 2) :=
  inIV_qd2_exact (by norm_num) (by norm_num) (by norm_num)
private lemma inIV_a02 : InIV a_0_2 ((-6 : ℝ) + (8 : ℝ) * Real.sqrt 2) :=
  inIV_qd2_exact (by norm_num) (by norm_num) (by norm_num)

private lemma inIV_s10 : InIV s_1_0 (16 : ℝ) :=
  inIV_qd2_exact (by norm_num) (by norm_num) (by norm_num)
private lemma inIV_s00 : InIV s_0_0 ((-32 : ℝ) + (-8 : ℝ) * Real.sqrt 2) :=
  inIV_qd2_exact (by norm_num) (by norm_num) (by norm_num)
private lemma inIV_s11 : InIV s_1_1 ((192 : ℝ) + (-128 : ℝ) * Real.sqrt 2) :=
  inIV_qd2_exact (by norm_num) (by norm_num) (by norm_num)
private lemma inIV_s01 : InIV s_0_1 ((-160 : ℝ) + (128 : ℝ) * Real.sqrt 2) :=
  inIV_qd2_exact (by norm_num) (by norm_num) (by norm_num)
private lemma inIV_s12 : InIV s_1_2 ((144 : ℝ) + (-96 : ℝ) * Real.sqrt 2) :=
  inIV_qd2_exact (by norm_num) (by norm_num) (by norm_num)
private lemma inIV_s02 : InIV s_0_2 ((192 : ℝ) + (-120 : ℝ) * Real.sqrt 2) :=
  inIV_qd2_exact (by norm_num) (by norm_num) (by norm_num)

private lemma inIV_e1 : InIV e1IV e_1 :=
  inIV_ivSub (by simpa [g0_0, g0IV_0] using inIV_qd2 (c0 := (-1, 7)) (c1 := (2, 7)) (by norm_num) (by norm_num))
             (by simpa [g0_1, g0IV_1] using inIV_qd2 (c0 := (-9, 7)) (c1 := (4, 7)) (by norm_num) (by norm_num))

private lemma inIV_e2 : InIV e2IV e_2 :=
  inIV_ivSub (by simpa [g0_0, g0IV_0] using inIV_qd2 (c0 := (-1, 7)) (c1 := (2, 7)) (by norm_num) (by norm_num))
             (by simpa [g0_2, g0IV_2] using inIV_qd2 (c0 := (3, 7)) (c1 := (-6, 7)) (by norm_num) (by norm_num))

private lemma inIV_alphaEval {I : IV} {s : ℝ} (hs : InIV I s)
    (h1 : expArgOk (ivNeg (ivMul e1IV I)) = true) (h2 : expArgOk (ivNeg (ivMul e2IV I)) = true) :
    InIV (alphaEvalIV I) (AlphaNorm s) := by
  have he1 := inIV_ivExp (inIV_ivNeg (inIV_ivMul inIV_e1 hs)) (by simpa [expArgOk] using h1)
  have he2 := inIV_ivExp (inIV_ivNeg (inIV_ivMul inIV_e2 hs)) (by simpa [expArgOk] using h2)
  unfold alphaEvalIV AlphaNorm
  exact inIV_ivAdd (inIV_ivAdd (inIV_ivAdd (inIV_ivMul inIV_a10 hs) inIV_a00)
    (inIV_ivMul (inIV_ivAdd (inIV_ivMul inIV_a11 hs) inIV_a01) he1))
    (inIV_ivMul (inIV_ivAdd (inIV_ivMul inIV_a12 hs) inIV_a02) he2)

private lemma inIV_alphaDerivEval {I : IV} {s : ℝ} (hs : InIV I s)
    (h1 : expArgOk (ivNeg (ivMul e1IV I)) = true) (h2 : expArgOk (ivNeg (ivMul e2IV I)) = true) :
    InIV (alphaDerivEvalIV I) (AlphaNormDeriv s) := by
  have he1 := inIV_ivExp (inIV_ivNeg (inIV_ivMul inIV_e1 hs)) (by simpa [expArgOk] using h1)
  have he2 := inIV_ivExp (inIV_ivNeg (inIV_ivMul inIV_e2 hs)) (by simpa [expArgOk] using h2)
  unfold alphaDerivEvalIV AlphaNormDeriv
  exact inIV_ivAdd (inIV_ivAdd inIV_a10
    (inIV_ivMul (inIV_ivSub inIV_a11 (inIV_ivMul inIV_e1 (inIV_ivAdd (inIV_ivMul inIV_a11 hs) inIV_a01))) he1))
    (inIV_ivMul (inIV_ivSub inIV_a12 (inIV_ivMul inIV_e2 (inIV_ivAdd (inIV_ivMul inIV_a12 hs) inIV_a02))) he2)

private lemma inIV_sigmaEval {I : IV} {s : ℝ} (hs : InIV I s)
    (h1 : expArgOk (ivNeg (ivMul e1IV I)) = true) (h2 : expArgOk (ivNeg (ivMul e2IV I)) = true) :
    InIV (sigmaEvalIV I) (SigmaNorm s) := by
  have he1 := inIV_ivExp (inIV_ivNeg (inIV_ivMul inIV_e1 hs)) (by simpa [expArgOk] using h1)
  have he2 := inIV_ivExp (inIV_ivNeg (inIV_ivMul inIV_e2 hs)) (by simpa [expArgOk] using h2)
  unfold sigmaEvalIV SigmaNorm
  exact inIV_ivAdd (inIV_ivAdd (inIV_ivAdd (inIV_ivMul inIV_s10 hs) inIV_s00)
    (inIV_ivMul (inIV_ivAdd (inIV_ivMul inIV_s11 hs) inIV_s01) he1))
    (inIV_ivMul (inIV_ivAdd (inIV_ivMul inIV_s12 hs) inIV_s02) he2)

private lemma inIV_sigmaDerivEval {I : IV} {s : ℝ} (hs : InIV I s)
    (h1 : expArgOk (ivNeg (ivMul e1IV I)) = true) (h2 : expArgOk (ivNeg (ivMul e2IV I)) = true) :
    InIV (sigmaDerivEvalIV I) (SigmaNormDeriv s) := by
  have he1 := inIV_ivExp (inIV_ivNeg (inIV_ivMul inIV_e1 hs)) (by simpa [expArgOk] using h1)
  have he2 := inIV_ivExp (inIV_ivNeg (inIV_ivMul inIV_e2 hs)) (by simpa [expArgOk] using h2)
  unfold sigmaDerivEvalIV SigmaNormDeriv
  exact inIV_ivAdd (inIV_ivAdd inIV_s10
    (inIV_ivMul (inIV_ivSub inIV_s11 (inIV_ivMul inIV_e1 (inIV_ivAdd (inIV_ivMul inIV_s11 hs) inIV_s01))) he1))
    (inIV_ivMul (inIV_ivSub inIV_s12 (inIV_ivMul inIV_e2 (inIV_ivAdd (inIV_ivMul inIV_s12 hs) inIV_s02))) he2)

private lemma checkList_sound (f : IV → IV) (g : ℝ → ℝ)
    (hg : ∀ I s, InIV I s → expArgOk (ivNeg (ivMul e1IV I)) = true → expArgOk (ivNeg (ivMul e2IV I)) = true → InIV (f I) (g s))
    (wantPos : Bool) (ls : List (ℤ × ℤ)) (cur targetHi : ℤ)
    (hdec : checkList f wantPos cur targetHi ls = true)
    {x : ℝ} (hlo : (cur : ℝ) ≤ (S_nat : ℝ) * x) (hhi : (S_nat : ℝ) * x ≤ (targetHi : ℝ)) :
    if wantPos then 0 < g x else g x < 0 := by
  induction ls generalizing cur with
  | nil => simp [checkList] at hdec
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    cases rest with
    | nil =>
      simp only [checkList, Bool.and_eq_true, decide_eq_true_eq] at hdec
      rcases hdec with ⟨⟨⟨⟨ha, hb⟩, hsgn⟩, h1⟩, h2⟩
      have hx : InIV (a, b) x := ⟨(by exact_mod_cast ha : (a : ℝ) ≤ cur).trans hlo, hhi.trans (by exact_mod_cast hb : (targetHi : ℝ) ≤ b)⟩
      have hval := hg (a, b) x hx h1 h2
      cases wantPos <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hsgn ⊢
      · have hneg : (S_nat : ℝ) * g x < 0 := lt_of_le_of_lt hval.2 (by exact_mod_cast hsgn)
        nlinarith only [hneg, S_posR]
      · have hpos : 0 < (S_nat : ℝ) * g x := lt_of_lt_of_le (by exact_mod_cast hsgn) hval.1
        nlinarith only [hpos, S_posR]
    | cons q rest' =>
      simp only [checkList, Bool.and_eq_true, decide_eq_true_eq] at hdec
      rcases hdec with ⟨⟨⟨⟨ha, hsgn⟩, h1⟩, h2⟩, hrest⟩
      rcases le_or_gt ((S_nat : ℝ) * x) (b : ℝ) with hxb | hbx
      · have hx : InIV (a, b) x := ⟨(by exact_mod_cast ha : (a : ℝ) ≤ cur).trans hlo, hxb⟩
        have hval := hg (a, b) x hx h1 h2
        cases wantPos <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hsgn ⊢
        · have hneg : (S_nat : ℝ) * g x < 0 := lt_of_le_of_lt hval.2 (by exact_mod_cast hsgn)
          nlinarith only [hneg, S_posR]
        · have hpos : 0 < (S_nat : ℝ) * g x := lt_of_lt_of_le (by exact_mod_cast hsgn) hval.1
          nlinarith only [hpos, S_posR]
      · exact ih b hrest hbx.le

lemma sigmaDeriv_neg_near0 {s : ℝ} (h0 : 0 ≤ s) (hhi : s ≤ 1 / 100) : SigmaNormDeriv s < 0 := by
  have hx : InIV (0, 43980465112) s := by
    have hdec : (0, 43980465112) = (idivDn (0 * S_val) 100, idivUp (1 * S_val) 100) := by decide
    rw [hdec]
    exact inIV_bounds (by norm_num) (by linarith) hhi
  rcases sDeriv0_ok with ⟨hneg, h1, h2⟩
  have hval := inIV_sigmaDerivEval hx h1 h2
  have hmul : (S_nat : ℝ) * SigmaNormDeriv s < 0 := lt_of_le_of_lt hval.2 (by exact_mod_cast hneg)
  nlinarith only [hmul, S_posR]

lemma alphaDeriv_neg_near0 {s : ℝ} (h0 : 0 ≤ s) (hhi : s ≤ 1 / 100) : AlphaNormDeriv s < 0 := by
  have hx : InIV (0, 43980465112) s := by
    have hdec : (0, 43980465112) = (idivDn (0 * S_val) 100, idivUp (1 * S_val) 100) := by decide
    rw [hdec]
    exact inIV_bounds (by norm_num) (by linarith) hhi
  rcases aDeriv0_ok with ⟨hneg, h1, h2⟩
  have hval := inIV_alphaDerivEval hx h1 h2
  have hmul : (S_nat : ℝ) * AlphaNormDeriv s < 0 := lt_of_le_of_lt hval.2 (by exact_mod_cast hneg)
  nlinarith only [hmul, S_posR]

lemma sigma_neg_mid {s : ℝ} (hlo : 1 / 100 ≤ s) (hhi : s ≤ 1.4344626) : SigmaNorm s < 0 := by
  have hloR : (43980465111 : ℤ) ≤ (S_nat : ℝ) * s := by
    have hl := (inIV_ivRat (p := 1) (q := 100) (by norm_num)).1
    have hd : (ivRat 1 100).1 = 43980465111 := by decide
    rw [hd] at hl
    norm_num at hl hlo ⊢
    nlinarith only [hl, hlo, S_posR]
  have hhiR : (S_nat : ℝ) * s ≤ (6308833233240 : ℤ) := by
    have hu := (inIV_ivRat (p := 14344626) (q := 10000000) (by norm_num)).2
    have hd : (ivRat 14344626 10000000).2 = 6308833233240 := by decide
    rw [hd] at hu
    norm_num at hu hhi ⊢
    nlinarith only [hu, hhi, S_posR]
  simpa using checkList_sound sigmaEvalIV SigmaNorm (fun _ _ hs h1 h2 => inIV_sigmaEval hs h1 h2) false sNegList 43980465111 6308833233240 sNeg_ok hloR hhiR

lemma sigma_pos_hi {s : ℝ} (hlo : 1.4344628 ≤ s) (hhi : s ≤ 8) : 0 < SigmaNorm s := by
  have hloR : (6308834112848 : ℤ) ≤ (S_nat : ℝ) * s := by
    have hl := (inIV_ivRat (p := 14344628) (q := 10000000) (by norm_num)).1
    have hd : (ivRat 14344628 10000000).1 = 6308834112848 := by decide
    rw [hd] at hl
    norm_num at hl hlo ⊢
    nlinarith only [hl, hlo, S_posR]
  have hhiR : (S_nat : ℝ) * s ≤ ((8 * S_val : ℤ) : ℝ) := by
    rw [Int.cast_mul, Int.cast_ofNat, S_val_eq]; nlinarith [S_posR]
  simpa using checkList_sound sigmaEvalIV SigmaNorm (fun _ _ hs h1 h2 => inIV_sigmaEval hs h1 h2) true sPosList 6308834112848 (8 * S_val) sPos_ok hloR hhiR

lemma sigmaDeriv_pos_win {s : ℝ} (hlo : 1.4344626 ≤ s) (hhi : s ≤ 1.4344628) : 0 < SigmaNormDeriv s := by
  have hx : InIV (6308833233239, 6308834112849) s := by
    have hd : (6308833233239, 6308834112849) = (idivDn (14344626 * S_val) 10000000, idivUp (14344628 * S_val) 10000000) := by decide
    rw [hd]; exact inIV_bounds (by norm_num) (by norm_num at *; linarith) (by norm_num at *; linarith)
  rcases sDerivWin_ok with ⟨hpos, h1, h2⟩
  have hval := inIV_sigmaDerivEval hx h1 h2
  have hmul : 0 < (S_nat : ℝ) * SigmaNormDeriv s := lt_of_lt_of_le (by exact_mod_cast hpos) hval.1
  nlinarith only [hmul, S_posR]

lemma alpha_neg_mid {s : ℝ} (hlo : 1 / 100 ≤ s) (hhi : s ≤ 2.4421840) : AlphaNorm s < 0 := by
  have hloR : (43980465111 : ℤ) ≤ (S_nat : ℝ) * s := by
    have hl := (inIV_ivRat (p := 1) (q := 100) (by norm_num)).1
    have hd : (ivRat 1 100).1 = 43980465111 := by decide
    rw [hd] at hl
    norm_num at hl hlo ⊢
    nlinarith only [hl, hlo, S_posR]
  have hhiR : (S_nat : ℝ) * s ≤ (10740838820675 : ℤ) := by
    have hu := (inIV_ivRat (p := 24421840) (q := 10000000) (by norm_num)).2
    have hd : (ivRat 24421840 10000000).2 = 10740838820675 := by decide
    rw [hd] at hu
    norm_num at hu hhi ⊢
    nlinarith only [hu, hhi, S_posR]
  simpa using checkList_sound alphaEvalIV AlphaNorm (fun _ _ hs h1 h2 => inIV_alphaEval hs h1 h2) false aNegList 43980465111 10740838820675 aNeg_ok hloR hhiR

lemma alpha_pos_hi {s : ℝ} (hlo : 2.4421842 ≤ s) (hhi : s ≤ 8) : 0 < AlphaNorm s := by
  have hloR : (10740839700283 : ℤ) ≤ (S_nat : ℝ) * s := by
    have hl := (inIV_ivRat (p := 24421842) (q := 10000000) (by norm_num)).1
    have hd : (ivRat 24421842 10000000).1 = 10740839700283 := by decide
    rw [hd] at hl
    norm_num at hl hlo ⊢
    nlinarith only [hl, hlo, S_posR]
  have hhiR : (S_nat : ℝ) * s ≤ ((8 * S_val : ℤ) : ℝ) := by
    rw [Int.cast_mul, Int.cast_ofNat, S_val_eq]; nlinarith [S_posR]
  simpa using checkList_sound alphaEvalIV AlphaNorm (fun _ _ hs h1 h2 => inIV_alphaEval hs h1 h2) true aPosList 10740839700283 (8 * S_val) aPos_ok hloR hhiR

lemma alphaDeriv_pos_win {s : ℝ} (hlo : 2.4421840 ≤ s) (hhi : s ≤ 2.4421842) : 0 < AlphaNormDeriv s := by
  have hx : InIV (10740838820674, 10740839700284) s := by
    have hd : (10740838820674, 10740839700284) = (idivDn (24421840 * S_val) 10000000, idivUp (24421842 * S_val) 10000000) := by decide
    rw [hd]; exact inIV_bounds (by norm_num) (by norm_num at *; linarith) (by norm_num at *; linarith)
  rcases aDerivWin_ok with ⟨hpos, h1, h2⟩
  have hval := inIV_alphaDerivEval hx h1 h2
  have hmul : 0 < (S_nat : ℝ) * AlphaNormDeriv s := lt_of_lt_of_le (by exact_mod_cast hpos) hval.1
  nlinarith only [hmul, S_posR]

end Sphere.Work.M536
