import Lean
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option warningAsError true
namespace LuPivot
structure Edge where
  lower : Nat
  upper : Nat
  component : Nat
  kind : Nat
  deriving DecidableEq, Repr
def edgeOK (e : Edge) : Bool :=
  e.lower < 512 && e.upper < 512 &&
  e.lower &&& e.upper == e.lower &&
  ((List.range 9).filter (fun i => (e.upper / 2^i) % 2 == 1 && (e.lower / 2^i) % 2 == 0)).length == 1
def arrow (e f : Edge) : Bool := f.lower &&& e.upper == f.lower
def succ (es : List Edge) (e : Edge) : List Edge := es.filter (arrow e)
def closed (es : List Edge) (starts : List Edge) : Bool :=
  starts.all fun e => (succ es e).all fun f => (succ es f).all fun g =>
    !(arrow g e) || (e.component == f.component && f.component == g.component)
def triangleCount (es starts : List Edge) : Nat :=
  (starts.map fun e => ((succ es e).map fun f => ((succ es f).filter (fun g => arrow g e)).length).foldl (·+·) 0).foldl (·+·) 0

def edges0 : List Edge := [
⟨0, 1, 0, 0⟩,
⟨0, 2, 0, 0⟩,
⟨0, 4, 0, 0⟩,
⟨0, 8, 0, 0⟩,
⟨0, 16, 0, 0⟩]

theorem wellformed0 : (edges0.all edgeOK) = true := by decide +kernel
#print axioms wellformed0

theorem closure0_0 : closed edges0 (edges0.drop 0 |>.take 12) = true := by decide +kernel
#print axioms closure0_0

def edges1 : List Edge := [
⟨1, 3, 185, 0⟩,
⟨2, 3, 185, 0⟩,
⟨4, 5, 179, 0⟩,
⟨4, 6, 179, 0⟩,
⟨4, 12, 179, 0⟩,
⟨4, 20, 179, 0⟩,
⟨4, 36, 179, 0⟩,
⟨8, 9, 180, 0⟩,
⟨8, 10, 180, 0⟩,
⟨16, 17, 181, 0⟩,
⟨16, 18, 181, 0⟩,
⟨32, 33, 182, 0⟩,
⟨32, 34, 182, 0⟩,
⟨64, 65, 183, 0⟩,
⟨64, 66, 183, 0⟩,
⟨64, 68, 183, 0⟩,
⟨64, 72, 183, 0⟩,
⟨64, 80, 183, 0⟩,
⟨64, 96, 183, 0⟩,
⟨128, 129, 184, 0⟩,
⟨128, 130, 184, 0⟩,
⟨128, 132, 184, 0⟩,
⟨128, 136, 184, 0⟩,
⟨128, 144, 184, 0⟩,
⟨128, 160, 184, 0⟩,
⟨256, 257, 186, 0⟩,
⟨256, 258, 186, 0⟩,
⟨256, 260, 186, 0⟩,
⟨256, 264, 186, 0⟩,
⟨256, 272, 186, 0⟩]

theorem wellformed1 : (edges1.all edgeOK) = true := by decide +kernel
#print axioms wellformed1

theorem closure1_0 : closed edges1 (edges1.drop 0 |>.take 12) = true := by decide +kernel
#print axioms closure1_0

theorem closure1_12 : closed edges1 (edges1.drop 12 |>.take 12) = true := by decide +kernel
#print axioms closure1_12

theorem closure1_24 : closed edges1 (edges1.drop 24 |>.take 12) = true := by decide +kernel
#print axioms closure1_24

def edges2 : List Edge := [
⟨3, 7, 149, 0⟩,
⟨3, 11, 149, 0⟩,
⟨5, 13, 168, 0⟩,
⟨6, 14, 150, 0⟩,
⟨6, 22, 150, 0⟩,
⟨9, 13, 168, 0⟩,
⟨10, 26, 151, 0⟩,
⟨12, 13, 168, 0⟩,
⟨17, 19, 152, 1⟩,
⟨17, 21, 152, 2⟩,
⟨18, 50, 153, 1⟩,
⟨20, 21, 152, 3⟩,
⟨24, 25, 155, 0⟩,
⟨33, 35, 169, 0⟩,
⟨34, 35, 169, 0⟩,
⟨36, 37, 156, 0⟩,
⟨36, 38, 156, 0⟩,
⟨36, 44, 156, 0⟩,
⟨40, 41, 157, 0⟩,
⟨40, 42, 157, 0⟩,
⟨48, 50, 153, 2⟩,
⟨48, 52, 153, 3⟩,
⟨48, 56, 153, 3⟩,
⟨65, 67, 170, 0⟩,
⟨66, 67, 170, 0⟩,
⟨68, 69, 159, 0⟩,
⟨68, 70, 159, 0⟩,
⟨68, 76, 159, 0⟩,
⟨68, 84, 159, 0⟩,
⟨68, 100, 159, 0⟩,
⟨68, 196, 159, 0⟩,
⟨72, 73, 160, 0⟩,
⟨72, 74, 160, 0⟩,
⟨80, 81, 161, 0⟩,
⟨80, 82, 161, 0⟩,
⟨96, 97, 162, 0⟩,
⟨96, 98, 162, 0⟩,
⟨129, 131, 171, 0⟩,
⟨130, 131, 171, 0⟩,
⟨132, 133, 163, 0⟩,
⟨132, 134, 163, 0⟩,
⟨132, 140, 163, 0⟩,
⟨132, 148, 163, 0⟩,
⟨132, 164, 163, 0⟩,
⟨136, 137, 164, 0⟩,
⟨136, 138, 164, 0⟩,
⟨144, 145, 165, 0⟩,
⟨144, 146, 165, 0⟩,
⟨160, 161, 166, 0⟩,
⟨160, 162, 166, 0⟩,
⟨192, 193, 167, 0⟩,
⟨192, 194, 167, 0⟩,
⟨257, 259, 178, 0⟩,
⟨258, 259, 178, 0⟩,
⟨260, 261, 172, 0⟩,
⟨260, 262, 172, 0⟩,
⟨260, 268, 172, 0⟩,
⟨260, 276, 172, 0⟩,
⟨260, 292, 172, 0⟩,
⟨264, 265, 173, 0⟩,
⟨264, 266, 173, 0⟩,
⟨272, 273, 174, 0⟩,
⟨272, 274, 174, 0⟩,
⟨288, 289, 175, 0⟩,
⟨288, 290, 175, 0⟩,
⟨320, 321, 176, 0⟩,
⟨320, 322, 176, 0⟩,
⟨320, 324, 176, 0⟩,
⟨320, 328, 176, 0⟩,
⟨320, 336, 176, 0⟩,
⟨320, 352, 176, 0⟩,
⟨384, 385, 177, 0⟩,
⟨384, 386, 177, 0⟩,
⟨384, 388, 177, 0⟩,
⟨384, 392, 177, 0⟩,
⟨384, 400, 177, 0⟩,
⟨384, 416, 177, 0⟩]

theorem wellformed2 : (edges2.all edgeOK) = true := by decide +kernel
#print axioms wellformed2

theorem closure2_0 : closed edges2 (edges2.drop 0 |>.take 12) = true := by decide +kernel
#print axioms closure2_0

theorem closure2_12 : closed edges2 (edges2.drop 12 |>.take 12) = true := by decide +kernel
#print axioms closure2_12

theorem closure2_24 : closed edges2 (edges2.drop 24 |>.take 12) = true := by decide +kernel
#print axioms closure2_24

theorem closure2_36 : closed edges2 (edges2.drop 36 |>.take 12) = true := by decide +kernel
#print axioms closure2_36

theorem closure2_48 : closed edges2 (edges2.drop 48 |>.take 12) = true := by decide +kernel
#print axioms closure2_48

theorem closure2_60 : closed edges2 (edges2.drop 60 |>.take 12) = true := by decide +kernel
#print axioms closure2_60

theorem closure2_72 : closed edges2 (edges2.drop 72 |>.take 12) = true := by decide +kernel
#print axioms closure2_72

def edges3 : List Edge := [
⟨7, 15, 133, 0⟩,
⟨11, 15, 133, 0⟩,
⟨13, 29, 85, 1⟩,
⟨14, 30, 86, 0⟩,
⟨14, 46, 86, 0⟩,
⟨19, 23, 87, 0⟩,
⟨19, 27, 87, 0⟩,
⟨19, 51, 87, 0⟩,
⟨19, 83, 87, 0⟩,
⟨21, 29, 85, 2⟩,
⟨21, 53, 85, 3⟩,
⟨21, 85, 85, 3⟩,
⟨22, 54, 135, 0⟩,
⟨25, 57, 89, 0⟩,
⟨26, 58, 90, 0⟩,
⟨26, 90, 90, 0⟩,
⟨28, 92, 91, 0⟩,
⟨28, 156, 91, 0⟩,
⟨35, 39, 134, 0⟩,
⟨37, 39, 134, 0⟩,
⟨38, 54, 135, 0⟩,
⟨41, 43, 92, 0⟩,
⟨42, 106, 93, 1⟩,
⟨44, 45, 94, 1⟩,
⟨44, 172, 94, 2⟩,
⟨49, 113, 139, 0⟩,
⟨50, 54, 135, 0⟩,
⟨52, 60, 136, 0⟩,
⟨56, 60, 136, 0⟩,
⟨67, 71, 137, 0⟩,
⟨69, 71, 137, 0⟩,
⟨70, 78, 95, 1⟩,
⟨70, 86, 95, 2⟩,
⟨73, 75, 96, 0⟩,
⟨73, 77, 96, 0⟩,
⟨74, 202, 97, 1⟩,
⟨76, 108, 98, 0⟩,
⟨76, 204, 98, 0⟩,
⟨81, 113, 139, 0⟩,
⟨82, 86, 95, 3⟩,
⟨84, 86, 95, 3⟩,
⟨88, 89, 99, 0⟩,
⟨97, 99, 100, 0⟩,
⟨97, 101, 100, 0⟩,
⟨97, 105, 100, 0⟩,
⟨98, 102, 101, 0⟩,
⟨100, 228, 102, 0⟩,
⟨104, 106, 93, 2⟩,
⟨104, 120, 93, 3⟩,
⟨104, 232, 93, 3⟩,
⟨112, 114, 104, 0⟩,
⟨112, 116, 104, 0⟩,
⟨131, 135, 140, 0⟩,
⟨133, 135, 140, 0⟩,
⟨134, 142, 141, 0⟩,
⟨137, 139, 105, 0⟩,
⟨137, 141, 105, 0⟩,
⟨137, 153, 105, 0⟩,
⟨137, 169, 105, 0⟩,
⟨137, 201, 105, 0⟩,
⟨138, 142, 141, 0⟩,
⟨140, 172, 94, 3⟩,
⟨145, 147, 106, 0⟩,
⟨145, 149, 106, 0⟩,
⟨146, 150, 142, 0⟩,
⟨148, 150, 142, 0⟩,
⟨152, 154, 107, 0⟩,
⟨161, 163, 108, 0⟩,
⟨161, 165, 108, 0⟩,
⟨162, 166, 109, 0⟩,
⟨162, 170, 109, 0⟩,
⟨164, 172, 94, 3⟩,
⟨168, 172, 94, 3⟩,
⟨176, 177, 110, 0⟩,
⟨176, 178, 110, 0⟩,
⟨176, 180, 110, 0⟩,
⟨176, 184, 110, 0⟩,
⟨176, 240, 110, 0⟩,
⟨176, 432, 110, 0⟩,
⟨193, 195, 144, 0⟩,
⟨194, 195, 144, 0⟩,
⟨196, 197, 111, 0⟩,
⟨200, 202, 97, 2⟩,
⟨200, 216, 97, 3⟩,
⟨208, 209, 113, 0⟩,
⟨208, 210, 113, 0⟩,
⟨208, 212, 113, 0⟩,
⟨259, 263, 114, 0⟩,
⟨259, 267, 114, 0⟩,
⟨261, 269, 145, 0⟩,
⟨262, 270, 115, 0⟩,
⟨262, 278, 115, 0⟩,
⟨265, 269, 145, 0⟩,
⟨266, 282, 116, 0⟩,
⟨268, 269, 145, 0⟩,
⟨273, 275, 117, 1⟩,
⟨273, 277, 117, 2⟩,
⟨274, 306, 118, 1⟩,
⟨276, 277, 117, 3⟩,
⟨280, 281, 120, 0⟩,
⟨289, 291, 146, 0⟩,
⟨290, 291, 146, 0⟩,
⟨292, 293, 121, 0⟩,
⟨292, 294, 121, 0⟩,
⟨292, 300, 121, 0⟩,
⟨296, 297, 122, 0⟩,
⟨296, 298, 122, 0⟩,
⟨304, 306, 118, 2⟩,
⟨304, 308, 118, 3⟩,
⟨304, 312, 118, 3⟩,
⟨321, 323, 147, 0⟩,
⟨322, 323, 147, 0⟩,
⟨324, 325, 124, 0⟩,
⟨324, 326, 124, 0⟩,
⟨324, 332, 124, 0⟩,
⟨324, 340, 124, 0⟩,
⟨324, 356, 124, 0⟩,
⟨324, 452, 124, 0⟩,
⟨328, 329, 125, 0⟩,
⟨328, 330, 125, 0⟩,
⟨336, 337, 126, 0⟩,
⟨336, 338, 126, 0⟩,
⟨352, 353, 127, 0⟩,
⟨352, 354, 127, 0⟩,
⟨385, 387, 148, 0⟩,
⟨386, 387, 148, 0⟩,
⟨388, 389, 128, 0⟩,
⟨388, 390, 128, 0⟩,
⟨388, 396, 128, 0⟩,
⟨388, 404, 128, 0⟩,
⟨388, 420, 128, 0⟩,
⟨392, 393, 129, 0⟩,
⟨392, 394, 129, 0⟩,
⟨400, 401, 130, 0⟩,
⟨400, 402, 130, 0⟩,
⟨416, 417, 131, 0⟩,
⟨416, 418, 131, 0⟩,
⟨448, 449, 132, 0⟩,
⟨448, 450, 132, 0⟩]

theorem wellformed3 : (edges3.all edgeOK) = true := by decide +kernel
#print axioms wellformed3

theorem closure3_0 : closed edges3 (edges3.drop 0 |>.take 12) = true := by decide +kernel
#print axioms closure3_0

theorem closure3_12 : closed edges3 (edges3.drop 12 |>.take 12) = true := by decide +kernel
#print axioms closure3_12

theorem closure3_24 : closed edges3 (edges3.drop 24 |>.take 12) = true := by decide +kernel
#print axioms closure3_24

theorem closure3_36 : closed edges3 (edges3.drop 36 |>.take 12) = true := by decide +kernel
#print axioms closure3_36

theorem closure3_48 : closed edges3 (edges3.drop 48 |>.take 12) = true := by decide +kernel
#print axioms closure3_48

theorem closure3_60 : closed edges3 (edges3.drop 60 |>.take 12) = true := by decide +kernel
#print axioms closure3_60

theorem closure3_72 : closed edges3 (edges3.drop 72 |>.take 12) = true := by decide +kernel
#print axioms closure3_72

theorem closure3_84 : closed edges3 (edges3.drop 84 |>.take 12) = true := by decide +kernel
#print axioms closure3_84

theorem closure3_96 : closed edges3 (edges3.drop 96 |>.take 12) = true := by decide +kernel
#print axioms closure3_96

theorem closure3_108 : closed edges3 (edges3.drop 108 |>.take 12) = true := by decide +kernel
#print axioms closure3_108

theorem closure3_120 : closed edges3 (edges3.drop 120 |>.take 12) = true := by decide +kernel
#print axioms closure3_120

theorem closure3_132 : closed edges3 (edges3.drop 132 |>.take 12) = true := by decide +kernel
#print axioms closure3_132

def edges4 : List Edge := [
⟨15, 31, 1, 0⟩,
⟨15, 47, 1, 0⟩,
⟨23, 55, 59, 0⟩,
⟨27, 59, 2, 0⟩,
⟨27, 91, 2, 0⟩,
⟨27, 155, 2, 0⟩,
⟨29, 61, 3, 0⟩,
⟨29, 93, 3, 0⟩,
⟨30, 62, 60, 0⟩,
⟨39, 55, 59, 0⟩,
⟨43, 107, 4, 0⟩,
⟨43, 171, 4, 0⟩,
⟨45, 109, 63, 0⟩,
⟨46, 62, 60, 0⟩,
⟨51, 55, 59, 0⟩,
⟨53, 55, 59, 0⟩,
⟨54, 55, 59, 0⟩,
⟨57, 121, 5, 0⟩,
⟨57, 185, 5, 0⟩,
⟨58, 122, 6, 0⟩,
⟨58, 186, 6, 0⟩,
⟨60, 124, 7, 0⟩,
⟨60, 188, 7, 0⟩,
⟨60, 316, 7, 0⟩,
⟨71, 79, 8, 1⟩,
⟨71, 87, 8, 2⟩,
⟨75, 203, 9, 1⟩,
⟨77, 109, 63, 0⟩,
⟨78, 94, 62, 0⟩,
⟨83, 87, 8, 3⟩,
⟨85, 87, 8, 3⟩,
⟨86, 94, 62, 0⟩,
⟨89, 217, 69, 0⟩,
⟨90, 218, 70, 0⟩,
⟨92, 220, 71, 0⟩,
⟨99, 103, 10, 1⟩,
⟨99, 115, 10, 2⟩,
⟨101, 109, 63, 0⟩,
⟨102, 110, 11, 0⟩,
⟨102, 118, 11, 0⟩,
⟨102, 230, 11, 0⟩,
⟨102, 358, 11, 0⟩,
⟨105, 109, 63, 0⟩,
⟨106, 234, 72, 0⟩,
⟨108, 109, 63, 0⟩,
⟨113, 115, 10, 3⟩,
⟨114, 242, 13, 0⟩,
⟨114, 370, 13, 0⟩,
⟨116, 117, 14, 1⟩,
⟨116, 244, 14, 2⟩,
⟨120, 248, 15, 0⟩,
⟨120, 376, 15, 0⟩,
⟨135, 143, 16, 0⟩,
⟨139, 203, 9, 2⟩,
⟨139, 395, 9, 3⟩,
⟨141, 157, 64, 0⟩,
⟨142, 158, 65, 0⟩,
⟨147, 151, 18, 0⟩,
⟨149, 157, 64, 0⟩,
⟨150, 158, 65, 0⟩,
⟨153, 217, 69, 0⟩,
⟨154, 218, 70, 0⟩,
⟨156, 220, 71, 0⟩,
⟨163, 167, 19, 1⟩,
⟨163, 179, 19, 2⟩,
⟨165, 173, 66, 0⟩,
⟨166, 174, 20, 0⟩,
⟨169, 173, 66, 0⟩,
⟨170, 234, 72, 0⟩,
⟨172, 173, 66, 0⟩,
⟨177, 179, 19, 3⟩,
⟨178, 179, 19, 3⟩,
⟨180, 181, 21, 0⟩,
⟨180, 182, 21, 0⟩,
⟨184, 440, 22, 0⟩,
⟨195, 211, 68, 0⟩,
⟨197, 199, 23, 0⟩,
⟨197, 205, 23, 0⟩,
⟨197, 213, 23, 0⟩,
⟨198, 206, 24, 0⟩,
⟨198, 214, 24, 0⟩,
⟨201, 233, 25, 1⟩,
⟨202, 458, 26, 0⟩,
⟨204, 220, 71, 0⟩,
⟨209, 211, 68, 0⟩,
⟨210, 211, 68, 0⟩,
⟨212, 220, 71, 0⟩,
⟨216, 220, 71, 0⟩,
⟨225, 227, 27, 1⟩,
⟨225, 481, 27, 2⟩,
⟨228, 229, 28, 0⟩,
⟨232, 233, 25, 2⟩,
⟨232, 236, 25, 3⟩,
⟨240, 244, 14, 3⟩,
⟨263, 271, 73, 0⟩,
⟨267, 271, 73, 0⟩,
⟨269, 285, 31, 1⟩,
⟨270, 286, 32, 0⟩,
⟨270, 302, 32, 0⟩,
⟨275, 279, 33, 0⟩,
⟨275, 283, 33, 0⟩,
⟨275, 307, 33, 0⟩,
⟨275, 339, 33, 0⟩,
⟨277, 285, 31, 2⟩,
⟨277, 309, 31, 3⟩,
⟨277, 341, 31, 3⟩,
⟨278, 310, 75, 0⟩,
⟨281, 313, 35, 0⟩,
⟨282, 314, 76, 0⟩,
⟨284, 348, 36, 0⟩,
⟨284, 412, 36, 0⟩,
⟨291, 295, 74, 0⟩,
⟨293, 295, 74, 0⟩,
⟨294, 310, 75, 0⟩,
⟨297, 299, 37, 0⟩,
⟨298, 314, 76, 0⟩,
⟨300, 301, 38, 1⟩,
⟨300, 428, 38, 2⟩,
⟨305, 369, 79, 0⟩,
⟨306, 310, 75, 0⟩,
⟨308, 372, 39, 1⟩,
⟨323, 327, 77, 0⟩,
⟨325, 327, 77, 0⟩,
⟨326, 334, 78, 0⟩,
⟨329, 331, 40, 0⟩,
⟨329, 333, 40, 0⟩,
⟨329, 345, 40, 0⟩,
⟨329, 361, 40, 0⟩,
⟨329, 457, 40, 0⟩,
⟨330, 334, 78, 0⟩,
⟨332, 364, 41, 0⟩,
⟨332, 460, 41, 0⟩,
⟨337, 369, 79, 0⟩,
⟨338, 342, 42, 1⟩,
⟨338, 346, 42, 2⟩,
⟨340, 372, 39, 2⟩,
⟨340, 468, 39, 3⟩,
⟨344, 346, 42, 3⟩,
⟨353, 355, 45, 1⟩,
⟨353, 357, 45, 2⟩,
⟨354, 362, 46, 0⟩,
⟨356, 357, 45, 3⟩,
⟨387, 403, 81, 0⟩,
⟨389, 391, 48, 0⟩,
⟨389, 397, 48, 0⟩,
⟨389, 405, 48, 0⟩,
⟨389, 421, 48, 0⟩,
⟨390, 398, 80, 0⟩,
⟨393, 409, 49, 0⟩,
⟨393, 425, 49, 0⟩,
⟨394, 398, 80, 0⟩,
⟨396, 428, 38, 3⟩,
⟨401, 403, 81, 0⟩,
⟨402, 406, 82, 0⟩,
⟨404, 406, 82, 0⟩,
⟨408, 410, 50, 1⟩,
⟨408, 472, 50, 2⟩,
⟨417, 419, 51, 1⟩,
⟨418, 419, 51, 2⟩,
⟨418, 422, 51, 3⟩,
⟨418, 426, 51, 3⟩,
⟨420, 428, 38, 3⟩,
⟨424, 488, 53, 0⟩,
⟨432, 433, 54, 0⟩,
⟨432, 434, 54, 0⟩,
⟨432, 436, 54, 0⟩,
⟨449, 451, 84, 0⟩,
⟨450, 451, 84, 0⟩,
⟨452, 453, 55, 0⟩,
⟨456, 472, 50, 3⟩,
⟨464, 465, 57, 0⟩,
⟨480, 481, 27, 3⟩]

theorem wellformed4 : (edges4.all edgeOK) = true := by decide +kernel
#print axioms wellformed4

theorem closure4_0 : closed edges4 (edges4.drop 0 |>.take 12) = true := by decide +kernel
#print axioms closure4_0

theorem closure4_12 : closed edges4 (edges4.drop 12 |>.take 12) = true := by decide +kernel
#print axioms closure4_12

theorem closure4_24 : closed edges4 (edges4.drop 24 |>.take 12) = true := by decide +kernel
#print axioms closure4_24

theorem closure4_36 : closed edges4 (edges4.drop 36 |>.take 12) = true := by decide +kernel
#print axioms closure4_36

theorem closure4_48 : closed edges4 (edges4.drop 48 |>.take 12) = true := by decide +kernel
#print axioms closure4_48

theorem closure4_60 : closed edges4 (edges4.drop 60 |>.take 12) = true := by decide +kernel
#print axioms closure4_60

theorem closure4_72 : closed edges4 (edges4.drop 72 |>.take 12) = true := by decide +kernel
#print axioms closure4_72

theorem closure4_84 : closed edges4 (edges4.drop 84 |>.take 12) = true := by decide +kernel
#print axioms closure4_84

theorem closure4_96 : closed edges4 (edges4.drop 96 |>.take 12) = true := by decide +kernel
#print axioms closure4_96

theorem closure4_108 : closed edges4 (edges4.drop 108 |>.take 12) = true := by decide +kernel
#print axioms closure4_108

theorem closure4_120 : closed edges4 (edges4.drop 120 |>.take 12) = true := by decide +kernel
#print axioms closure4_120

theorem closure4_132 : closed edges4 (edges4.drop 132 |>.take 12) = true := by decide +kernel
#print axioms closure4_132

theorem closure4_144 : closed edges4 (edges4.drop 144 |>.take 12) = true := by decide +kernel
#print axioms closure4_144

theorem closure4_156 : closed edges4 (edges4.drop 156 |>.take 12) = true := by decide +kernel
#print axioms closure4_156

theorem closure4_168 : closed edges4 (edges4.drop 168 |>.take 12) = true := by decide +kernel
#print axioms closure4_168

end LuPivot
