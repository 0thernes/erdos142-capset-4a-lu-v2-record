import Lean
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option warningAsError true
namespace Guard
structure Edge where
  lower : Nat
  upper : Nat
  pivot : Nat
  delay : Nat
  deriving DecidableEq, Repr
def arrow (e f : Edge) : Bool := f.lower &&& e.upper == f.lower
def succ (es : List Edge) (e : Edge) : List Edge := es.filter (arrow e)
def closed (es starts : List Edge) : Bool :=
  starts.all fun e => (succ es e).all fun f => (succ es f).all fun g =>
  !(arrow g e) || (e == f && f == g)
def adjacent (lo hi : List Edge) : Bool :=
  lo.all fun e => hi.all fun f =>
    e.upper != f.lower &&
    (!(e.lower &&& f.lower == e.lower) ||
      (f.pivot < ((List.range 15).find? fun i => (f.lower / 2^i) % 2 == 1 && (e.lower / 2^i) % 2 == 0).getD 0))
def pop (m : Nat) : Nat := ((List.range 15).filter (fun i => m / 2^i % 2 == 1)).length
def good (r : Nat) (e : Edge) : Bool :=
  (pop e.lower == r) && e.lower < 32768 && e.upper < 32768 &&
  (e.lower / 2^e.pivot % 2 == 0) && e.upper == e.lower + 2^e.pivot &&
  e.pivot < 15 && e.delay ==
    ((List.range 15).filter (fun i => e.lower / 2^i % 2 == 1)).foldl
      (fun s i => s + (i - ((List.range i).filter (fun j => e.lower / 2^j % 2 == 1)).length)) 0
      + ((List.range (e.pivot+1)).filter (fun i => e.lower / 2^i % 2 == 0)).length

def layer0 : List Edge := [
⟨63, 127, 6, 1⟩,
⟨95, 223, 7, 3⟩,
⟨111, 239, 7, 4⟩,
⟨207, 463, 8, 7⟩,
⟨399, 415, 4, 7⟩,
⟨1167, 1183, 4, 9⟩,
⟨4239, 4255, 4, 11⟩,
⟨8335, 8351, 4, 12⟩,
⟨783, 799, 4, 9⟩,
⟨2319, 2335, 4, 11⟩,
⟨119, 247, 7, 5⟩,
⟨215, 471, 8, 8⟩,
⟨407, 439, 5, 9⟩,
⟨1175, 1207, 5, 11⟩,
⟨4247, 4279, 5, 13⟩,
⟨8343, 8375, 5, 14⟩,
⟨231, 487, 8, 9⟩,
⟨423, 935, 9, 12⟩,
⟨455, 967, 9, 13⟩,
⟨123, 251, 7, 6⟩,
⟨219, 475, 8, 9⟩,
⟨411, 923, 9, 12⟩,
⟨1179, 1211, 5, 12⟩,
⟨4251, 4283, 5, 14⟩,
⟨8347, 8379, 5, 15⟩,
⟨795, 827, 5, 12⟩,
⟨235, 491, 8, 10⟩,
⟨427, 431, 2, 10⟩,
⟨459, 971, 9, 14⟩,
⟨243, 499, 8, 11⟩,
⟨435, 443, 3, 12⟩,
⟨1203, 1459, 8, 16⟩,
⟨467, 979, 9, 15⟩,
⟨1235, 1239, 2, 14⟩,
⟨4307, 4311, 2, 16⟩,
⟨851, 855, 2, 14⟩,
⟨483, 995, 9, 16⟩,
⟨125, 253, 7, 7⟩,
⟨221, 477, 8, 10⟩,
⟨413, 445, 5, 11⟩,
⟨1181, 1213, 5, 13⟩,
⟨4253, 4285, 5, 15⟩,
⟨8349, 8381, 5, 16⟩,
⟨2333, 2365, 5, 15⟩,
⟨237, 493, 8, 11⟩,
⟨429, 941, 9, 14⟩,
⟨461, 973, 9, 15⟩,
⟨245, 501, 8, 12⟩,
⟨437, 949, 9, 15⟩,
⟨469, 981, 9, 16⟩,
⟨249, 505, 8, 13⟩,
⟨441, 953, 9, 16⟩,
⟨1241, 1243, 1, 16⟩,
⟨126, 254, 7, 8⟩,
⟨222, 478, 8, 11⟩,
⟨414, 446, 5, 12⟩,
⟨1182, 1214, 5, 14⟩,
⟨4254, 4286, 5, 16⟩,
⟨798, 830, 5, 14⟩,
⟨2334, 2366, 5, 16⟩,
⟨238, 494, 8, 12⟩,
⟨430, 942, 9, 15⟩,
⟨462, 974, 9, 16⟩,
⟨246, 502, 8, 13⟩,
⟨438, 950, 9, 16⟩,
⟨250, 506, 8, 14⟩,
⟨252, 508, 8, 15⟩]

theorem valid0 : (layer0.all (good 6)) = true := by decide +kernel
#print axioms valid0
theorem closure0_0 : closed layer0 (layer0.drop 0 |>.take 8) = true := by decide +kernel
#print axioms closure0_0
theorem closure0_8 : closed layer0 (layer0.drop 8 |>.take 8) = true := by decide +kernel
#print axioms closure0_8
theorem closure0_16 : closed layer0 (layer0.drop 16 |>.take 8) = true := by decide +kernel
#print axioms closure0_16
theorem closure0_24 : closed layer0 (layer0.drop 24 |>.take 8) = true := by decide +kernel
#print axioms closure0_24
theorem closure0_32 : closed layer0 (layer0.drop 32 |>.take 8) = true := by decide +kernel
#print axioms closure0_32
theorem closure0_40 : closed layer0 (layer0.drop 40 |>.take 8) = true := by decide +kernel
#print axioms closure0_40
theorem closure0_48 : closed layer0 (layer0.drop 48 |>.take 8) = true := by decide +kernel
#print axioms closure0_48
theorem closure0_56 : closed layer0 (layer0.drop 56 |>.take 8) = true := by decide +kernel
#print axioms closure0_56
theorem closure0_64 : closed layer0 (layer0.drop 64 |>.take 8) = true := by decide +kernel
#print axioms closure0_64
def layer1 : List Edge := [
⟨191, 255, 6, 2⟩,
⟨319, 383, 6, 3⟩,
⟨575, 639, 6, 4⟩,
⟨1087, 1151, 6, 5⟩,
⟨2111, 2175, 6, 6⟩,
⟨4159, 4223, 6, 7⟩,
⟨8255, 8319, 6, 8⟩,
⟨16447, 16511, 6, 9⟩,
⟨351, 479, 7, 5⟩,
⟨607, 863, 8, 7⟩,
⟨1119, 1247, 7, 7⟩,
⟨2143, 2399, 8, 9⟩,
⟨4191, 4319, 7, 9⟩,
⟨8287, 8415, 7, 10⟩,
⟨16479, 16607, 7, 11⟩,
⟨671, 703, 5, 6⟩,
⟨2207, 2239, 5, 8⟩,
⟨16543, 16799, 8, 13⟩,
⟨1311, 1343, 5, 8⟩,
⟨4383, 4415, 5, 10⟩,
⟨8479, 8511, 5, 11⟩,
⟨16671, 16703, 5, 12⟩,
⟨1567, 1599, 5, 9⟩,
⟨2591, 2623, 5, 10⟩,
⟨4639, 4671, 5, 11⟩,
⟨8735, 8767, 5, 12⟩,
⟨16927, 16959, 5, 13⟩,
⟨3103, 3135, 5, 11⟩,
⟨5151, 5183, 5, 12⟩,
⟨9247, 9279, 5, 13⟩,
⟨17439, 17471, 5, 14⟩,
⟨6175, 6207, 5, 13⟩,
⟨10271, 10303, 5, 14⟩,
⟨18463, 18495, 5, 15⟩,
⟨12319, 12351, 5, 15⟩,
⟨20511, 20543, 5, 16⟩,
⟨367, 495, 7, 6⟩,
⟨623, 751, 7, 7⟩,
⟨1135, 1391, 8, 9⟩,
⟨2159, 2287, 7, 9⟩,
⟨4207, 4463, 8, 11⟩,
⟨8303, 8559, 8, 12⟩,
⟨16495, 16751, 8, 13⟩,
⟨687, 943, 8, 9⟩,
⟨1199, 1215, 4, 8⟩,
⟨2223, 2479, 8, 11⟩,
⟨4271, 4287, 4, 10⟩,
⟨8367, 8383, 4, 11⟩,
⟨16559, 16575, 4, 12⟩,
⟨815, 831, 4, 8⟩,
⟨1327, 1455, 7, 11⟩,
⟨2351, 2367, 4, 10⟩,
⟨4399, 4527, 7, 13⟩,
⟨8495, 8623, 7, 14⟩,
⟨16687, 16815, 7, 15⟩,
⟨1583, 1647, 6, 11⟩,
⟨2607, 2671, 6, 12⟩,
⟨4655, 4783, 7, 14⟩,
⟨8751, 8815, 6, 14⟩,
⟨16943, 17007, 6, 15⟩,
⟨3119, 3247, 7, 14⟩,
⟨5167, 5295, 7, 15⟩,
⟨9263, 9327, 6, 15⟩,
⟨6191, 6319, 7, 16⟩,
⟨719, 735, 4, 8⟩,
⟨1231, 1263, 5, 10⟩,
⟨2255, 2271, 4, 10⟩,
⟨4303, 4335, 5, 12⟩,
⟨8399, 8431, 5, 13⟩,
⟨16591, 16623, 5, 14⟩,
⟨847, 879, 5, 10⟩,
⟨1359, 1375, 4, 10⟩,
⟨2383, 2415, 5, 12⟩,
⟨4431, 4447, 4, 12⟩,
⟨8527, 8543, 4, 13⟩,
⟨16719, 16735, 4, 14⟩,
⟨1615, 1743, 7, 13⟩,
⟨2639, 2767, 7, 14⟩,
⟨4687, 4703, 4, 13⟩,
⟨8783, 8911, 7, 16⟩,
⟨3151, 3167, 4, 13⟩,
⟨5199, 5215, 4, 14⟩,
⟨17487, 17503, 4, 16⟩,
⟨6223, 6239, 4, 15⟩,
⟨10319, 10335, 4, 16⟩,
⟨911, 975, 6, 12⟩,
⟨1423, 1487, 6, 13⟩,
⟨2447, 2511, 6, 14⟩,
⟨4495, 4559, 6, 15⟩,
⟨8591, 8655, 6, 16⟩,
⟨1679, 1695, 4, 12⟩,
⟨2703, 2719, 4, 13⟩,
⟨4751, 4815, 6, 16⟩,
⟨8847, 8863, 4, 15⟩,
⟨17039, 17055, 4, 16⟩,
⟨3215, 3279, 6, 16⟩,
⟨9359, 9375, 4, 16⟩,
⟨1807, 1823, 4, 13⟩,
⟨2831, 2847, 4, 14⟩,
⟨4879, 4911, 5, 16⟩,
⟨8975, 8991, 4, 16⟩,
⟨3343, 3359, 4, 15⟩,
⟨5391, 5407, 4, 16⟩,
⟨3599, 3615, 4, 16⟩,
⟨375, 503, 7, 7⟩,
⟨631, 759, 7, 8⟩,
⟨1143, 1271, 7, 9⟩,
⟨2167, 2295, 7, 10⟩,
⟨4215, 4343, 7, 11⟩,
⟨8311, 8439, 7, 12⟩,
⟨16503, 16631, 7, 13⟩,
⟨695, 1719, 10, 11⟩,
⟨2231, 2743, 9, 13⟩,
⟨16567, 17079, 9, 16⟩,
⟨823, 887, 6, 10⟩,
⟨1335, 1399, 6, 11⟩,
⟨2359, 2423, 6, 12⟩,
⟨4407, 4471, 6, 13⟩,
⟨8503, 8567, 6, 14⟩,
⟨16695, 16759, 6, 15⟩,
⟨1591, 1847, 8, 14⟩,
⟨2615, 2871, 8, 15⟩,
⟨4663, 4727, 6, 14⟩,
⟨8759, 8887, 7, 16⟩,
⟨3127, 3191, 6, 14⟩,
⟨5175, 5239, 6, 15⟩,
⟨6199, 6263, 6, 16⟩,
⟨727, 983, 8, 11⟩,
⟨2263, 2519, 8, 13⟩,
⟨16599, 16855, 8, 16⟩,
⟨1367, 1495, 7, 13⟩,
⟨4439, 4567, 7, 15⟩,
⟨8535, 8663, 7, 16⟩,
⟨1623, 1631, 3, 12⟩,
⟨2647, 2655, 3, 13⟩,
⟨4695, 4823, 7, 16⟩,
⟨8791, 8799, 3, 15⟩,
⟨16983, 16991, 3, 16⟩,
⟨3159, 3287, 7, 16⟩,
⟨9303, 9311, 3, 16⟩,
⟨919, 927, 3, 11⟩,
⟨1431, 1439, 3, 12⟩,
⟨2455, 2463, 3, 13⟩,
⟨4503, 4511, 3, 14⟩,
⟨8599, 8607, 3, 15⟩,
⟨1687, 1751, 6, 15⟩,
⟨2711, 2775, 6, 16⟩,
⟨4759, 4767, 3, 15⟩,
⟨3223, 3231, 3, 15⟩,
⟨5271, 5279, 3, 16⟩,
⟨1815, 1879, 6, 16⟩,
⟨4887, 4895, 3, 16⟩,
⟨743, 999, 8, 12⟩,
⟨1255, 1511, 8, 13⟩,
⟨2279, 2535, 8, 14⟩,
⟨4327, 4583, 8, 15⟩,
⟨8423, 8679, 8, 16⟩,
⟨871, 1895, 10, 14⟩,
⟨2407, 2919, 9, 16⟩,
⟨1639, 1655, 4, 14⟩,
⟨2663, 2679, 4, 15⟩,
⟨4711, 4719, 3, 15⟩,
⟨3175, 3183, 3, 15⟩,
⟨5223, 5231, 3, 16⟩,
⟨1447, 1463, 4, 14⟩,
⟨2471, 2487, 4, 15⟩,
⟨4519, 4535, 4, 16⟩,
⟨1703, 1711, 3, 14⟩,
⟨2727, 2735, 3, 15⟩,
⟨1831, 1839, 3, 15⟩,
⟨2855, 2863, 3, 16⟩,
⟨379, 507, 7, 8⟩,
⟨635, 763, 7, 9⟩,
⟨1147, 1275, 7, 10⟩,
⟨2171, 2299, 7, 11⟩,
⟨4219, 4347, 7, 12⟩,
⟨8315, 8443, 7, 13⟩,
⟨16507, 16635, 7, 14⟩,
⟨699, 955, 8, 11⟩,
⟨2235, 2747, 9, 14⟩,
⟨16571, 16827, 8, 16⟩,
⟨1339, 1403, 6, 12⟩,
⟨2363, 2427, 6, 13⟩,
⟨4411, 4475, 6, 14⟩,
⟨8507, 8571, 6, 15⟩,
⟨1595, 1659, 6, 13⟩,
⟨2619, 2875, 8, 16⟩,
⟨4667, 4731, 6, 15⟩,
⟨8763, 8827, 6, 16⟩,
⟨3131, 3195, 6, 15⟩,
⟨5179, 5243, 6, 16⟩,
⟨731, 987, 8, 12⟩,
⟨2267, 2523, 8, 14⟩,
⟨1371, 1883, 9, 15⟩,
⟨2395, 2907, 9, 16⟩,
⟨4443, 4571, 7, 16⟩,
⟨1627, 1755, 7, 15⟩,
⟨2651, 2683, 5, 15⟩,
⟨1435, 1467, 5, 14⟩,
⟨2459, 2491, 5, 15⟩,
⟨1259, 1515, 8, 14⟩,
⟨2283, 2539, 8, 15⟩,
⟨4331, 4587, 8, 16⟩,
⟨875, 891, 4, 13⟩,
⟨1387, 1899, 9, 16⟩,
⟨939, 1003, 6, 15⟩,
⟨1707, 1723, 4, 16⟩,
⟨1483, 1499, 4, 16⟩,
⟨755, 1011, 8, 14⟩,
⟨2291, 2547, 8, 16⟩,
⟨1395, 1523, 7, 16⟩,
⟨947, 951, 2, 14⟩,
⟨381, 509, 7, 9⟩,
⟨637, 765, 7, 10⟩,
⟨1149, 1277, 7, 11⟩,
⟨2173, 2301, 7, 12⟩,
⟨4221, 4349, 7, 13⟩,
⟨8317, 8445, 7, 14⟩,
⟨16509, 16637, 7, 15⟩,
⟨701, 1725, 10, 13⟩,
⟨2237, 2493, 8, 14⟩,
⟨829, 893, 6, 12⟩,
⟨1341, 1405, 6, 13⟩,
⟨4413, 4477, 6, 15⟩,
⟨8509, 8573, 6, 16⟩,
⟨1597, 1853, 8, 16⟩,
⟨2621, 2685, 6, 15⟩,
⟨4669, 4733, 6, 16⟩,
⟨3133, 3197, 6, 16⟩,
⟨733, 989, 8, 13⟩,
⟨2269, 2781, 9, 16⟩,
⟨861, 1885, 10, 15⟩,
⟨1373, 1501, 7, 15⟩,
⟨2397, 2429, 5, 15⟩,
⟨1629, 1661, 5, 15⟩,
⟨925, 957, 5, 14⟩,
⟨749, 1005, 8, 14⟩,
⟨1261, 1517, 8, 15⟩,
⟨2285, 2541, 8, 16⟩,
⟨877, 1901, 10, 16⟩,
⟨1453, 1469, 4, 16⟩,
⟨757, 1013, 8, 15⟩,
⟨1269, 1525, 8, 16⟩,
⟨761, 1017, 8, 16⟩]

theorem valid1 : (layer1.all (good 7)) = true := by decide +kernel
#print axioms valid1
theorem closure1_0 : closed layer1 (layer1.drop 0 |>.take 8) = true := by decide +kernel
#print axioms closure1_0
theorem closure1_8 : closed layer1 (layer1.drop 8 |>.take 8) = true := by decide +kernel
#print axioms closure1_8
theorem closure1_16 : closed layer1 (layer1.drop 16 |>.take 8) = true := by decide +kernel
#print axioms closure1_16
theorem closure1_24 : closed layer1 (layer1.drop 24 |>.take 8) = true := by decide +kernel
#print axioms closure1_24
theorem closure1_32 : closed layer1 (layer1.drop 32 |>.take 8) = true := by decide +kernel
#print axioms closure1_32
theorem closure1_40 : closed layer1 (layer1.drop 40 |>.take 8) = true := by decide +kernel
#print axioms closure1_40
theorem closure1_48 : closed layer1 (layer1.drop 48 |>.take 8) = true := by decide +kernel
#print axioms closure1_48
theorem closure1_56 : closed layer1 (layer1.drop 56 |>.take 8) = true := by decide +kernel
#print axioms closure1_56
theorem closure1_64 : closed layer1 (layer1.drop 64 |>.take 8) = true := by decide +kernel
#print axioms closure1_64
theorem closure1_72 : closed layer1 (layer1.drop 72 |>.take 8) = true := by decide +kernel
#print axioms closure1_72
theorem closure1_80 : closed layer1 (layer1.drop 80 |>.take 8) = true := by decide +kernel
#print axioms closure1_80
theorem closure1_88 : closed layer1 (layer1.drop 88 |>.take 8) = true := by decide +kernel
#print axioms closure1_88
theorem closure1_96 : closed layer1 (layer1.drop 96 |>.take 8) = true := by decide +kernel
#print axioms closure1_96
theorem closure1_104 : closed layer1 (layer1.drop 104 |>.take 8) = true := by decide +kernel
#print axioms closure1_104
theorem closure1_112 : closed layer1 (layer1.drop 112 |>.take 8) = true := by decide +kernel
#print axioms closure1_112
theorem closure1_120 : closed layer1 (layer1.drop 120 |>.take 8) = true := by decide +kernel
#print axioms closure1_120
theorem closure1_128 : closed layer1 (layer1.drop 128 |>.take 8) = true := by decide +kernel
#print axioms closure1_128
theorem closure1_136 : closed layer1 (layer1.drop 136 |>.take 8) = true := by decide +kernel
#print axioms closure1_136
theorem closure1_144 : closed layer1 (layer1.drop 144 |>.take 8) = true := by decide +kernel
#print axioms closure1_144
theorem closure1_152 : closed layer1 (layer1.drop 152 |>.take 8) = true := by decide +kernel
#print axioms closure1_152
theorem closure1_160 : closed layer1 (layer1.drop 160 |>.take 8) = true := by decide +kernel
#print axioms closure1_160
theorem closure1_168 : closed layer1 (layer1.drop 168 |>.take 8) = true := by decide +kernel
#print axioms closure1_168
theorem closure1_176 : closed layer1 (layer1.drop 176 |>.take 8) = true := by decide +kernel
#print axioms closure1_176
theorem closure1_184 : closed layer1 (layer1.drop 184 |>.take 8) = true := by decide +kernel
#print axioms closure1_184
theorem closure1_192 : closed layer1 (layer1.drop 192 |>.take 8) = true := by decide +kernel
#print axioms closure1_192
theorem closure1_200 : closed layer1 (layer1.drop 200 |>.take 8) = true := by decide +kernel
#print axioms closure1_200
theorem closure1_208 : closed layer1 (layer1.drop 208 |>.take 8) = true := by decide +kernel
#print axioms closure1_208
theorem closure1_216 : closed layer1 (layer1.drop 216 |>.take 8) = true := by decide +kernel
#print axioms closure1_216
theorem closure1_224 : closed layer1 (layer1.drop 224 |>.take 8) = true := by decide +kernel
#print axioms closure1_224
theorem closure1_232 : closed layer1 (layer1.drop 232 |>.take 8) = true := by decide +kernel
#print axioms closure1_232
theorem closure1_240 : closed layer1 (layer1.drop 240 |>.take 8) = true := by decide +kernel
#print axioms closure1_240
theorem adj : adjacent layer0 layer1 = true := by decide +kernel
#print axioms adj
theorem weight : ((layer0 ++ layer1).map (fun e => 2^(16-e.delay))).foldl (·+·) 0 = 95437 := by decide +kernel
#print axioms weight
end Guard
