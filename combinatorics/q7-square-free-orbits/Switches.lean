/- Short certificates for the seven-cube. Core Lean only.
   Bit x of the j-th word records incidence in direction 2^j at vertex x.
   The geometric interpretation and the catalogue comparison are separate. -/
namespace SevenCube

def dirs : List (Nat × Nat) :=
  [(1,  0xfcfc3ffcfc3ffcfc3f3fc03f3fc03f3f),
   (2,  0x5f5ffa5f5ffa5f5ffafa05fafa05fafa),
   (4,  0xbbbbddbbbbddbbbbdddd22dddd22dddd),
   (8,  0x6969e7e7e7e796969696ffffffff6969),
   (16, 0xe796e79669e769e7ff69ff6996ff96ff),
   (32, 0x96e7e76996e7e76969ffff9669ffff96),
   (64, 0xe7e718e7e718e7e7e7e718e7e718e7e7)]

def full : Nat := 2^128 - 1
-- Toggle the coordinate of step d, exchanging the two halves of each 2d-block.
def move (d s : Nat) : Nat :=
  let low := full / (2^d+1)
  ((s &&& low) <<< d) ||| ((s >>> d) &&& low)

def pop : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, v => (v % 2) + pop k (v / 2)

def reflected (s : Nat) : Nat := dirs.foldl (fun a p => move p.1 a) s

-- Both ends agree on every edge. Count incidences twice.
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem endpoints : dirs.all (fun p => move p.1 p.2 == p.2) = true := by decide +kernel
theorem incidenceCount : (dirs.map (fun p => pop 128 p.2)).sum = 608 := by decide +kernel

-- In a completed (d,e) square two diagonally opposite corners both have d and e.
theorem noSquares :
    dirs.all (fun p => dirs.all (fun q =>
      let corners := p.2 &&& q.2
      p.1 >= q.1 || (corners &&& move p.1 (move q.1 corners)) == 0)) = true := by
  decide +kernel

theorem everyAntipodeDiffers :
    dirs.foldl (fun a p => a ||| (p.2 ^^^ reflected p.2)) 0 = full := by
  decide +kernel

-- Abstract preservation of a matching pair. f maps vertices, g relabels stars.
theorem transports {V W A B : Type} (s : V → A) (t : W → B)
    (ant : V → V) (opp : W → W) (f : V → W) (g : A → B)
    (h : ∀ x, f (ant x) = opp (f x)) (k : ∀ x, t (f x) = g (s x))
    (m : ∃ x, s x = s (ant x)) : ∃ y, t y = t (opp y) := by
  obtain ⟨x, hx⟩ := m
  exact ⟨f x, by rw [← h, k, k, hx]⟩

-- Count per layer given the two square-cover inequalities and the edge total.
theorem tight (m r p s : Nat) (size : 132+s = m+r+p+72)
    (rim : m+3*r ≤ 72+2*s) (spoke : 3*p+36 ≤ 72+s) :
    36 ≤ m ∧ (m = 36 → r+p = 24+s ∧ m+3*r = 72+2*s ∧ 3*p = 36+s) := by
  omega

-- A missing spoke propagates around the four parity classes.
theorem propagate (X Y : Bool → Bool → Prop)
    (h : ∀ a b, X a b → Y a (!b)) (k : ∀ a b, Y a b → X (!a) b)
    (start : ∃ a b, X a b ∨ Y a b) : ∀ a b, X a b ∨ Y a b := by
  obtain ⟨i,j,hij⟩ := start
  have seed : ∃ a b, X a b := by
    rcases hij with x|y
    · exact ⟨i,j,x⟩
    · exact ⟨!i,j,k i j y⟩
  obtain ⟨a,b,x⟩ := seed
  have y := h a b x
  have z := k a (!b) y
  have w := h (!a) (!b) z
  intro c d
  cases a <;> cases b <;> cases c <;> cases d <;> first | left; assumption | right; assumption

-- A stronger observation suffices. If s > 0 all four groups are nonempty.
-- In a saturated pole slice the smaller spoke group cannot be a singleton.
theorem intact (s a b c d : Nat) (cap : 24+s ≤ 36)
    (total : s = 3*(a+b+c+d))
    (reach : 0 < s → 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d)
    (sat : 24+s = 36 → 2 ≤ a) : s = 0 := by omega

#print axioms endpoints
#print axioms incidenceCount
#print axioms noSquares
#print axioms everyAntipodeDiffers
#print axioms transports
#print axioms tight
#print axioms propagate
#print axioms intact
end SevenCube
