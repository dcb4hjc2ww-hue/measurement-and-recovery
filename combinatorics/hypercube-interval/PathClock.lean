import Timing

/-  One more coordinate for a path in a binary cube.
    All rounds are synchronous, including when there are competing forces. -/
namespace PathClock
open Timing
variable {I : Type} [DecidableEq I]
abbrev Point (I : Type) := I → Bool

def flip (p : I) (x : Point I) : Point I := fun a => if a = p then !x a else x a
def Edge (x y : Point I) := ∃ p, flip p x = y

@[simp] theorem toggle (p : I) (x : Point I) : flip p x p = !x p := by simp [flip]
@[simp] theorem twice (p : I) (x : Point I) : flip p (flip p x) = x := by
  funext a; by_cases e : a = p <;> simp [flip, e]
theorem commute (p q : I) (x : Point I) : flip p (flip q x) = flip q (flip p x) := by
  funext a; unfold flip; split <;> split <;> simp_all
theorem Edge.sym {x y : Point I} (e : Edge x y) : Edge y x := by
  obtain ⟨p,rfl⟩ := e
  exact ⟨p, twice _ _⟩
theorem change {x y : Point I} (e : Edge x y) (p : I) (h : x p ≠ y p) :
    y = flip p x := by
  obtain ⟨q,rfl⟩ := e
  by_cases f : p = q
  · rw [f]
  · exact False.elim (h (by simp [flip,f]))
theorem different (p : I) (x : Point I) : flip p x p ≠ x p := by
  rw [toggle]; cases x p <;> decide
theorem flipEdge (p : I) {x y : Point I} (e : Edge x y) :
    Edge (flip p x) (flip p y) := by
  obtain ⟨q,rfl⟩ := e
  exact ⟨q, commute _ _ _⟩
theorem square {a b c : Point I} (ab : Edge a b) (bc : Edge b c) (ac : a ≠ c) :
    ∃ z, Edge a z ∧ Edge c z ∧ z ≠ b := by
  obtain ⟨p,rfl⟩ := ab
  obtain ⟨q,rfl⟩ := bc
  refine ⟨flip q a,⟨q,rfl⟩,⟨p,by rw [commute, twice]⟩,?_⟩
  intro h; apply ac; rw [← h, twice]

inductive Node (I : Type) where
  | lo : Point I → Node I
  | hi : Point I → Node I
open Node
def E : Node I → Node I → Prop
  | lo x, lo y | hi x, hi y => Edge x y
  | lo x, hi y | hi x, lo y => x = y

namespace Path
def Exact (A : Node I → Prop) (t : Nat) :=
  (∀ v, Blue E A t v) ∧ ∀ u, u < t → ¬ (∀ v, Blue E A u v)

end Path
end PathClock
