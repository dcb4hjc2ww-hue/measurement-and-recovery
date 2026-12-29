import PathClock

/-! A recursively reflected Gray order and its two slot rules. -/
namespace Quarter
open PathClock
variable {I : Type} [DecidableEq I] {n : Nat}

def put (s : Bool) (x : Point I) : Point (Option I)
  | none => s
  | some i => x i

omit [DecidableEq I] in
@[simp] theorem putEq {s t : Bool} {x y : Point I} :
    put s x = put t y ↔ s = t ∧ x = y := by
  constructor
  · intro h; exact ⟨congrFun h none, funext fun i => congrFun h (some i)⟩
  · rintro ⟨rfl,rfl⟩; rfl

omit [DecidableEq I] in
theorem unfoldPut (x : Point (Option I)) : x = put (x none) (fun i => x (some i)) := by
  funext p; cases p <;> rfl

theorem putEdge {s t : Bool} {x y : Point I} :
    Edge (put s x) (put t y) ↔ (s ≠ t ∧ x = y) ∨ (s = t ∧ Edge x y) := by
  have h0 : flip none (put s x) = put (!s) x := by
    funext p; cases p <;> simp [PathClock.flip,put]
  have h1 (a : I) : flip (some a) (put s x) = put s (flip a x) := by
    funext p; cases p <;> simp [PathClock.flip,put]
  constructor
  · rintro ⟨_|a,h⟩
    · rw [h0,putEq] at h
      exact Or.inl ⟨by rw [← h.1]; cases s <;> decide,h.2⟩
    · rw [h1,putEq] at h; exact Or.inr ⟨h.1,a,h.2⟩
  · rintro (⟨ne,rfl⟩|⟨rfl,p,rfl⟩)
    · exact ⟨none,by rw [h0,putEq]; cases s <;> cases t <;> simp_all⟩
    · exact ⟨some p,h1 p⟩

structure Walk (I : Type) [DecidableEq I] (n : Nat) where
  g : Nat → Point I
  c : Nat → Bool
  p : Nat → Bool
  inj : ∀ {i j}, i < n → j < n → g i = g j → i = j
  onto : ∀ x, ∃ i, i < n ∧ x = g i
  step : ∀ {i}, i + 1 < n → Edge (g i) (g (i+1))
  alt : ∀ {i j}, i < n → j < n → Edge (g i) (g j) → p i ≠ p j
  chord : ∀ {i j}, i+1 < j → j < n → Edge (g i) (g j) → c j = !(c (i+1))
  mirror : ∀ {i j}, i+1 < j → j < n → Edge (g i) (g j) → Edge (g (i+1)) (g (j-1))

def weave {α : Type} (a b : Nat → α) (j : Nat) :=
  if j%2=0 then a (j/2) else b (j/2)

@[simp] theorem ev {α : Type} (a b : Nat → α) (i : Nat) : weave a b (2*i) = a i := by
  unfold weave; rw [if_pos (by omega), show 2*i/2 = i by omega]
@[simp] theorem od {α : Type} (a b : Nat → α) (i : Nat) : weave a b (2*i+1) = b i := by
  unfold weave; rw [if_neg (by omega), show (2*i+1)/2 = i by omega]
theorem cases2 (j : Nat) : ∃ i, j = 2*i ∨ j = 2*i+1 := ⟨j/2,by omega⟩
theorem other {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

namespace Walk
variable (w : Walk I n) {i j : Nat}
def L (i : Nat) := put (w.p i) (w.g i)
def R (i : Nat) := put (!w.p i) (w.g i)

theorem ll (hi : i < n) (hj : j < n) : ¬Edge (w.L i) (w.L j) := by
  rw [L,L,putEdge]
  rintro (⟨ne,e⟩|⟨e,h⟩)
  · exact ne (congrArg w.p (w.inj hi hj e))
  · exact w.alt hi hj h e

theorem rr (hi : i < n) (hj : j < n) : ¬Edge (w.R i) (w.R j) := by
  rw [R,R,putEdge]
  rintro (⟨ne,e⟩|⟨e,h⟩)
  · exact ne (congrArg (fun z => !w.p z) (w.inj hi hj e))
  · exact w.alt hi hj h (by simpa using e)

theorem lr (hi : i < n) (hj : j < n) :
    Edge (w.L i) (w.R j) ↔ i = j ∨ Edge (w.g i) (w.g j) := by
  rw [L,R,putEdge]
  constructor
  · rintro (⟨_,e⟩|⟨_,h⟩)
    · exact Or.inl (w.inj hi hj e)
    · exact Or.inr h
  · rintro (rfl|e)
    · exact Or.inl ⟨by cases w.p i <;> decide,rfl⟩
    · exact Or.inr ⟨other (w.alt hi hj e),e⟩

theorem rl (hi : i < n) (hj : j < n) :
    Edge (w.R i) (w.L j) ↔ i = j ∨ Edge (w.g i) (w.g j) := by
  constructor
  · intro h; exact ((w.lr hj hi).mp h.sym).imp Eq.symm Edge.sym
  · intro h; exact ((w.lr hj hi).mpr (h.imp Eq.symm Edge.sym)).sym


def double : Walk (Option I) (2*n) where
  g := weave w.L w.R
  c := weave w.c w.p
  p := weave (fun _ => false) (fun _ => true)
  inj := by
    intro a b ha hb h
    obtain ⟨i,rfl|rfl⟩ := cases2 a <;> obtain ⟨j,rfl|rfl⟩ := cases2 b <;>
      simp only [ev,od,L,R,putEq] at h <;>
      have hij := w.inj (i:=i) (j:=j) (by omega) (by omega) h.2 <;> subst j <;>
      first | rfl | (have ne := h.1; cases e : w.p i <;> simp [e] at ne)
  onto := by
    intro x
    obtain ⟨i,hi,h⟩ := w.onto (fun j => x (some j))
    have eq := unfoldPut x; rw [h] at eq
    by_cases e : x none = w.p i
    · exact ⟨2*i,by omega,by rw [ev,L,← e]; exact eq⟩
    · exact ⟨2*i+1,by omega,by rw [od,R,← other e]; exact eq⟩
  step := by
    intro a ha
    obtain ⟨i,rfl|rfl⟩ := cases2 a
    · rw [ev,od,w.lr (by omega) (by omega)]
      exact Or.inl rfl
    · rw [od,show 2*i+1+1=2*(i+1) by omega,ev,w.rl (by omega) (by omega)]
      exact Or.inr (w.step (by omega))
  alt := by
    intro a b ha hb h
    obtain ⟨i,rfl|rfl⟩ := cases2 a <;> obtain ⟨j,rfl|rfl⟩ := cases2 b <;>
      simp only [ev,od] at h ⊢
    · exact False.elim (w.ll (by omega) (by omega) h)
    · decide
    · decide
    · exact False.elim (w.rr (by omega) (by omega) h)
  chord := by
    intro a b ab hb h
    obtain ⟨i,rfl|rfl⟩ := cases2 a <;> obtain ⟨j,rfl|rfl⟩ := cases2 b <;>
      simp only [ev,od] at h ⊢
    · exact False.elim (w.ll (by omega) (by omega) h)
    · have e := ((w.lr (by omega) (by omega)).mp h).resolve_left (by omega)
      exact other (w.alt (by omega) (by omega) e.sym)
    · rw [show 2*i+1+1=2*(i+1) by omega,ev]
      exact w.chord (by omega) (by omega) (((w.rl (by omega) (by omega)).mp h).resolve_left (by omega))
    · exact False.elim (w.rr (by omega) (by omega) h)
  mirror := by
    intro a b ab hb h
    obtain ⟨i,rfl|rfl⟩ := cases2 a <;> obtain ⟨j,rfl|rfl⟩ := cases2 b <;>
      simp only [ev,od] at h ⊢
    · exact False.elim (w.ll (by omega) (by omega) h)
    · rw [show 2*j+1-1=2*j by omega,ev]
      exact (w.rl (by omega) (by omega)).mpr ((w.lr (by omega) (by omega)).mp h)
    · rw [show 2*i+1+1=2*(i+1) by omega,show 2*j-1=2*(j-1)+1 by omega,ev,od]
      apply (w.lr (by omega) (by omega)).mpr
      exact Or.inr (w.mirror (by omega) (by omega) (((w.rl (by omega) (by omega)).mp h).resolve_left (by omega)))
    · exact False.elim (w.rr (by omega) (by omega) h)

def base : Walk Empty 1 where
  g := fun _ => Empty.elim
  p := fun _ => false
  c := fun _ => false
  inj := by intros; omega
  onto := fun _ => ⟨0,by decide,funext fun j => nomatch j⟩
  step := by intros; omega
  alt := by rintro _ _ _ _ ⟨p,_⟩; exact nomatch p
  chord := by intros; omega
  mirror := by intros; omega

end Walk
end Quarter

