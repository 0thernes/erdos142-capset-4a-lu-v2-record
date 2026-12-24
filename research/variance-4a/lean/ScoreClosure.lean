import Lean
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option warningAsError true
namespace LuScore
structure Row where
  kind : Nat
  mask : Nat
  scalar : Int
  deriving DecidableEq, Repr
def rows : List Row := [
⟨0, 0, 0⟩,
⟨1, 7, 1⟩,
⟨1, 7, -1⟩,
⟨1, 14, 1⟩,
⟨1, 14, -1⟩,
⟨1, 19, 1⟩,
⟨1, 19, -1⟩,
⟨1, 25, 1⟩,
⟨1, 25, -1⟩,
⟨1, 28, 1⟩,
⟨1, 28, -1⟩,
⟨1, 37, 1⟩,
⟨1, 37, -1⟩,
⟨1, 41, 1⟩,
⟨1, 41, -1⟩,
⟨1, 42, 1⟩,
⟨1, 42, -1⟩,
⟨1, 50, 1⟩,
⟨1, 50, -1⟩,
⟨1, 52, 1⟩,
⟨1, 52, -1⟩,
⟨2, 0, 1⟩,
⟨2, 0, -1⟩,
⟨3, 62, 1⟩,
⟨3, 62, -1⟩,
⟨3, 61, 1⟩,
⟨3, 61, -1⟩,
⟨3, 59, 1⟩,
⟨3, 59, -1⟩,
⟨3, 55, 1⟩,
⟨3, 55, -1⟩,
⟨3, 47, 1⟩,
⟨3, 47, -1⟩,
⟨3, 31, 1⟩,
⟨3, 31, -1⟩,
⟨4, 56, 0⟩,
⟨4, 49, 0⟩,
⟨4, 44, 0⟩,
⟨4, 38, 0⟩,
⟨4, 35, 0⟩,
⟨4, 26, 0⟩,
⟨4, 22, 0⟩,
⟨4, 21, 0⟩,
⟨4, 13, 0⟩,
⟨4, 11, 0⟩,
⟨5, 55, 0⟩,
⟨5, 47, 0⟩,
⟨5, 31, 0⟩]

def bit (r : Row) (i : Nat) : Nat := (r.mask / 2^i) % 2
def compatible (n : Nat) (a b c : Row) : Bool :=
  (List.range n).all fun i => bit a i + bit b i + bit c i != 2
def marked (r : Row) : Bool := r.kind >= 3
def dest (r : Row) : Nat := if bit r 5 == 1 then 2 else if r.kind == 3 || r.kind == 5 then 1 else 0
def goodState (r : Row) (s : Nat) : Bool := marked r == (s == 2)
def score0 (r : Row) (e : Int) : Int :=
  6 * r.scalar * e - 2 + (if r.kind == 2 && r.scalar*e == -1 then 18 else 0)
    + (if r.kind == 5 then 18 else 0)
def needs (r : Row) (e : Int) : Bool := r.kind == 1 && r.scalar * e == -1
def score (r : Row) (s : Nat) (e : Int) : Int :=
  score0 r e + if needs r e && s == 0 then 9 else 0
def safe (a b c : Row) (states : List (Nat × Nat × Nat)) : Bool :=
  let e : Int := if (a.scalar+b.scalar+c.scalar)%3 == 1 then 1 else -1
  if !compatible 6 a b c || (a.scalar+b.scalar+c.scalar)%3 == 0 then true else
  states.all fun (i,j,k) =>
    if !(goodState a i && goodState b j && goodState c k) then true else
      let raw := score0 a e + score0 b e + score0 c e
      let adj := score a i e + score b j e + score c k e
      adj >= 0 && (raw >= 0 ||
        (raw == -18 && adj == 0 &&
          (if a.kind == 1 then needs a e && i == 0 else a.kind == 4) &&
          (if b.kind == 1 then needs b e && j == 0 else b.kind == 4) &&
          (if c.kind == 1 then needs c e && k == 0 else c.kind == 4) &&
          [a,b,c].countP (fun r => r.kind == 1) == 2))
def checkScore (a : Row) (states : List (Nat × Nat × Nat)) : Bool :=
  rows.all fun b => rows.all fun c => safe a b c states
def ancestor (a b c : Row) : Bool :=
  if a.kind != 1 || bit a 5 != 0 || bit b 5 != 0 || bit c 5 != 1 || !compatible 5 a b c then true else
    if (b.scalar+c.scalar)%3 == 0 then true else
      marked b != marked c
def checkAncestor (a : Row) : Bool := rows.all fun b => rows.all fun c => ancestor a b c
def feasible : List (Nat × Nat × Nat) := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 0), (0, 2, 2), (1, 0, 0), (1, 1, 1), (1, 2, 2), (2, 0, 0), (2, 0, 2), (2, 1, 2), (2, 2, 0), (2, 2, 1), (2, 2, 2)]

def upstream (a : Row) : Bool := rows.all fun b => rows.all fun c =>
  !compatible 5 a b c || feasible.contains (dest a,dest b,dest c)
theorem hguard : feasible.all (fun (a,b,c) => a != 1 || !((b == 2) != (c == 2))) = true := by decide +kernel
#print axioms hguard
theorem score_chunk0 : ((rows.drop 0 |>.take 2).all (fun a => checkScore a feasible)) = true := by decide +kernel
#print axioms score_chunk0
theorem ancestor_chunk0 : ((rows.drop 0 |>.take 2).all (checkAncestor)) = true := by decide +kernel
#print axioms ancestor_chunk0
theorem upstream_chunk0 : ((rows.drop 0 |>.take 2).all (upstream)) = true := by decide +kernel
#print axioms upstream_chunk0
theorem score_chunk2 : ((rows.drop 2 |>.take 2).all (fun a => checkScore a feasible)) = true := by decide +kernel
#print axioms score_chunk2
theorem ancestor_chunk2 : ((rows.drop 2 |>.take 2).all (checkAncestor)) = true := by decide +kernel
#print axioms ancestor_chunk2
theorem upstream_chunk2 : ((rows.drop 2 |>.take 2).all (upstream)) = true := by decide +kernel
#print axioms upstream_chunk2
theorem score_chunk4 : ((rows.drop 4 |>.take 2).all (fun a => checkScore a feasible)) = true := by decide +kernel
#print axioms score_chunk4
theorem ancestor_chunk4 : ((rows.drop 4 |>.take 2).all (checkAncestor)) = true := by decide +kernel
#print axioms ancestor_chunk4
theorem upstream_chunk4 : ((rows.drop 4 |>.take 2).all (upstream)) = true := by decide +kernel
#print axioms upstream_chunk4
theorem score_chunk6 : ((rows.drop 6 |>.take 2).all (fun a => checkScore a feasible)) = true := by decide +kernel
#print axioms score_chunk6
theorem ancestor_chunk6 : ((rows.drop 6 |>.take 2).all (checkAncestor)) = true := by decide +kernel
#print axioms ancestor_chunk6
theorem upstream_chunk6 : ((rows.drop 6 |>.take 2).all (upstream)) = true := by decide +kernel
#print axioms upstream_chunk6
theorem score_chunk8 : ((rows.drop 8 |>.take 2).all (fun a => checkScore a feasible)) = true := by decide +kernel
#print axioms score_chunk8
theorem ancestor_chunk8 : ((rows.drop 8 |>.take 2).all (checkAncestor)) = true := by decide +kernel
#print axioms ancestor_chunk8
theorem upstream_chunk8 : ((rows.drop 8 |>.take 2).all (upstream)) = true := by decide +kernel
#print axioms upstream_chunk8
theorem score_chunk10 : ((rows.drop 10 |>.take 2).all (fun a => checkScore a feasible)) = true := by decide +kernel
#print axioms score_chunk10
theorem ancestor_chunk10 : ((rows.drop 10 |>.take 2).all (checkAncestor)) = true := by decide +kernel
#print axioms ancestor_chunk10
theorem upstream_chunk10 : ((rows.drop 10 |>.take 2).all (upstream)) = true := by decide +kernel
#print axioms upstream_chunk10
theorem score_chunk12 : ((rows.drop 12 |>.take 2).all (fun a => checkScore a feasible)) = true := by decide +kernel
#print axioms score_chunk12
theorem ancestor_chunk12 : ((rows.drop 12 |>.take 2).all (checkAncestor)) = true := by decide +kernel
#print axioms ancestor_chunk12
theorem upstream_chunk12 : ((rows.drop 12 |>.take 2).all (upstream)) = true := by decide +kernel
#print axioms upstream_chunk12
theorem score_chunk14 : ((rows.drop 14 |>.take 2).all (fun a => checkScore a feasible)) = true := by decide +kernel
#print axioms score_chunk14
theorem ancestor_chunk14 : ((rows.drop 14 |>.take 2).all (checkAncestor)) = true := by decide +kernel
#print axioms ancestor_chunk14
theorem upstream_chunk14 : ((rows.drop 14 |>.take 2).all (upstream)) = true := by decide +kernel
#print axioms upstream_chunk14
theorem score_chunk16 : ((rows.drop 16 |>.take 2).all (fun a => checkScore a feasible)) = true := by decide +kernel
#print axioms score_chunk16
theorem ancestor_chunk16 : ((rows.drop 16 |>.take 2).all (checkAncestor)) = true := by decide +kernel
#print axioms ancestor_chunk16
theorem upstream_chunk16 : ((rows.drop 16 |>.take 2).all (upstream)) = true := by decide +kernel
#print axioms upstream_chunk16
theorem score_chunk18 : ((rows.drop 18 |>.take 2).all (fun a => checkScore a feasible)) = true := by decide +kernel
#print axioms score_chunk18
theorem ancestor_chunk18 : ((rows.drop 18 |>.take 2).all (checkAncestor)) = true := by decide +kernel
#print axioms ancestor_chunk18
theorem upstream_chunk18 : ((rows.drop 18 |>.take 2).all (upstream)) = true := by decide +kernel
#print axioms upstream_chunk18
theorem score_chunk20 : ((rows.drop 20 |>.take 2).all (fun a => checkScore a feasible)) = true := by decide +kernel
#print axioms score_chunk20
theorem ancestor_chunk20 : ((rows.drop 20 |>.take 2).all (checkAncestor)) = true := by decide +kernel
#print axioms ancestor_chunk20
theorem upstream_chunk20 : ((rows.drop 20 |>.take 2).all (upstream)) = true := by decide +kernel
#print axioms upstream_chunk20
theorem score_chunk22 : ((rows.drop 22 |>.take 2).all (fun a => checkScore a feasible)) = true := by decide +kernel
#print axioms score_chunk22
theorem ancestor_chunk22 : ((rows.drop 22 |>.take 2).all (checkAncestor)) = true := by decide +kernel
#print axioms ancestor_chunk22
theorem upstream_chunk22 : ((rows.drop 22 |>.take 2).all (upstream)) = true := by decide +kernel
#print axioms upstream_chunk22
theorem score_chunk24 : ((rows.drop 24 |>.take 2).all (fun a => checkScore a feasible)) = true := by decide +kernel
#print axioms score_chunk24
theorem ancestor_chunk24 : ((rows.drop 24 |>.take 2).all (checkAncestor)) = true := by decide +kernel
#print axioms ancestor_chunk24
theorem upstream_chunk24 : ((rows.drop 24 |>.take 2).all (upstream)) = true := by decide +kernel
#print axioms upstream_chunk24
theorem score_chunk26 : ((rows.drop 26 |>.take 2).all (fun a => checkScore a feasible)) = true := by decide +kernel
#print axioms score_chunk26
theorem ancestor_chunk26 : ((rows.drop 26 |>.take 2).all (checkAncestor)) = true := by decide +kernel
#print axioms ancestor_chunk26
theorem upstream_chunk26 : ((rows.drop 26 |>.take 2).all (upstream)) = true := by decide +kernel
#print axioms upstream_chunk26
theorem score_chunk28 : ((rows.drop 28 |>.take 2).all (fun a => checkScore a feasible)) = true := by decide +kernel
#print axioms score_chunk28
theorem ancestor_chunk28 : ((rows.drop 28 |>.take 2).all (checkAncestor)) = true := by decide +kernel
#print axioms ancestor_chunk28
theorem upstream_chunk28 : ((rows.drop 28 |>.take 2).all (upstream)) = true := by decide +kernel
#print axioms upstream_chunk28
theorem score_chunk30 : ((rows.drop 30 |>.take 2).all (fun a => checkScore a feasible)) = true := by decide +kernel
#print axioms score_chunk30
theorem ancestor_chunk30 : ((rows.drop 30 |>.take 2).all (checkAncestor)) = true := by decide +kernel
#print axioms ancestor_chunk30
theorem upstream_chunk30 : ((rows.drop 30 |>.take 2).all (upstream)) = true := by decide +kernel
#print axioms upstream_chunk30
theorem score_chunk32 : ((rows.drop 32 |>.take 2).all (fun a => checkScore a feasible)) = true := by decide +kernel
#print axioms score_chunk32
theorem ancestor_chunk32 : ((rows.drop 32 |>.take 2).all (checkAncestor)) = true := by decide +kernel
#print axioms ancestor_chunk32
theorem upstream_chunk32 : ((rows.drop 32 |>.take 2).all (upstream)) = true := by decide +kernel
#print axioms upstream_chunk32
theorem score_chunk34 : ((rows.drop 34 |>.take 2).all (fun a => checkScore a feasible)) = true := by decide +kernel
#print axioms score_chunk34
theorem ancestor_chunk34 : ((rows.drop 34 |>.take 2).all (checkAncestor)) = true := by decide +kernel
#print axioms ancestor_chunk34
theorem upstream_chunk34 : ((rows.drop 34 |>.take 2).all (upstream)) = true := by decide +kernel
#print axioms upstream_chunk34
theorem score_chunk36 : ((rows.drop 36 |>.take 2).all (fun a => checkScore a feasible)) = true := by decide +kernel
#print axioms score_chunk36
theorem ancestor_chunk36 : ((rows.drop 36 |>.take 2).all (checkAncestor)) = true := by decide +kernel
#print axioms ancestor_chunk36
theorem upstream_chunk36 : ((rows.drop 36 |>.take 2).all (upstream)) = true := by decide +kernel
#print axioms upstream_chunk36
theorem score_chunk38 : ((rows.drop 38 |>.take 2).all (fun a => checkScore a feasible)) = true := by decide +kernel
#print axioms score_chunk38
theorem ancestor_chunk38 : ((rows.drop 38 |>.take 2).all (checkAncestor)) = true := by decide +kernel
#print axioms ancestor_chunk38
theorem upstream_chunk38 : ((rows.drop 38 |>.take 2).all (upstream)) = true := by decide +kernel
#print axioms upstream_chunk38
theorem score_chunk40 : ((rows.drop 40 |>.take 2).all (fun a => checkScore a feasible)) = true := by decide +kernel
#print axioms score_chunk40
theorem ancestor_chunk40 : ((rows.drop 40 |>.take 2).all (checkAncestor)) = true := by decide +kernel
#print axioms ancestor_chunk40
theorem upstream_chunk40 : ((rows.drop 40 |>.take 2).all (upstream)) = true := by decide +kernel
#print axioms upstream_chunk40
theorem score_chunk42 : ((rows.drop 42 |>.take 2).all (fun a => checkScore a feasible)) = true := by decide +kernel
#print axioms score_chunk42
theorem ancestor_chunk42 : ((rows.drop 42 |>.take 2).all (checkAncestor)) = true := by decide +kernel
#print axioms ancestor_chunk42
theorem upstream_chunk42 : ((rows.drop 42 |>.take 2).all (upstream)) = true := by decide +kernel
#print axioms upstream_chunk42
theorem score_chunk44 : ((rows.drop 44 |>.take 2).all (fun a => checkScore a feasible)) = true := by decide +kernel
#print axioms score_chunk44
theorem ancestor_chunk44 : ((rows.drop 44 |>.take 2).all (checkAncestor)) = true := by decide +kernel
#print axioms ancestor_chunk44
theorem upstream_chunk44 : ((rows.drop 44 |>.take 2).all (upstream)) = true := by decide +kernel
#print axioms upstream_chunk44
theorem score_chunk46 : ((rows.drop 46 |>.take 2).all (fun a => checkScore a feasible)) = true := by decide +kernel
#print axioms score_chunk46
theorem ancestor_chunk46 : ((rows.drop 46 |>.take 2).all (checkAncestor)) = true := by decide +kernel
#print axioms ancestor_chunk46
theorem upstream_chunk46 : ((rows.drop 46 |>.take 2).all (upstream)) = true := by decide +kernel
#print axioms upstream_chunk46
end LuScore
