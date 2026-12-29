import GrayClock

/-! Synchronous lower bound. A white witness may be the source itself. -/
namespace Quarter.Walk
open PathClock Node Timing
variable {I : Type} [DecidableEq I] {n k i j t v : Nat} {s r : Bool} (w : Walk I n)
variable {x y z : Node (Option I)}

abbrev White (k t : Nat) (x : Node (Option I)) := ¬ w.BlueAt k t x
def Block (k t : Nat) (x y : Node (Option I)) :=
  w.White k t x ∨ ∃ z, E x z ∧ z ≠ y ∧ w.White k t z

theorem survives (old : w.White k t y)
    (block : ∀ x, E y x → w.Block k t x y) : w.White k (t+1) y := by
  rintro (h|⟨x,e,b,rest⟩)
  · exact old h
  have e' : E y x := by
    cases x <;> cases y
    · exact Edge.sym e
    · exact Eq.symm e
    · exact Eq.symm e
    · exact Edge.sym e
  rcases block x e' with h|⟨z,a,ne,h⟩
  · exact h b
  · exact h (rest z a ne)

theorem witness (a : E x z) (ne : z ≠ y) (h : w.White k t z) : w.Block k t x y :=
  Or.inr ⟨z,a,ne,h⟩

theorem blockA (h : w.White k t (w.A i s)) (ne : w.A i s ≠ y) :
    w.Block k t (w.A i r) y := by
  by_cases e : r = s
  · subst r; exact Or.inl h
  · exact w.witness (z:=w.A i s) (putEdge.mpr (Or.inl ⟨e,rfl⟩)) ne h

theorem blockB (h : w.White k t (w.B i s)) (ne : w.B i s ≠ y) :
    w.Block k t (w.B i r) y := by
  by_cases e : r = s
  · subst r; exact Or.inl h
  · exact w.witness (z:=w.B i s) (putEdge.mpr (Or.inl ⟨e,rfl⟩)) ne h

theorem diff (hi : i < n) (hj : j < n) (e : Edge (w.g i) (w.g j)) : i ≠ j :=
  fun f => (w.alt hi hj e) (congrArg w.p f)

theorem completeSquare (hi : i < n) (hj : j < n) (a : Edge (w.g i) (w.g v))
    (b : Edge (w.g v) (w.g j)) (ne : i ≠ j) :
    ∃ u, u < n ∧ Edge (w.g i) (w.g u) ∧ Edge (w.g j) (w.g u) ∧ u ≠ v := by
  obtain ⟨x,ax,bx,neq⟩ := PathClock.square a b (fun e => ne (w.inj hi hj e))
  obtain ⟨u,hu,rfl⟩ := w.onto x
  exact ⟨u,hu,ax,bx,fun h => neq (congrArg w.g h)⟩

structure Guard (k t : Nat) : Prop where
  rail : ∀ i, t < i → i ≤ k → w.White k t (w.A i (w.c i))
  back : ∀ i, t ≤ i → i < k → w.White k t (w.B i (w.b i))
  last : ∀ s, w.White k t (w.B k s)
  ring : ∀ v i, v < n → (v < t ∨ k < v) → t < i → i ≤ k → Edge (w.g v) (w.g i) →
    w.White k t (w.B v (w.c i))

theorem beginGuard (hk : k < n) : w.Guard k 0 where
  rail := fun i pos le blue => blue i pos le rfl
  back := by
    rintro i _ hi ⟨j,hj,h⟩
    obtain ⟨a,b⟩ := putEq.mp h
    have := w.inj (by omega) (by omega) b
    subst j; unfold Walk.b at a; cases e : w.c (i+1) <;> simp [e] at a
  last := by
    rintro s ⟨j,hj,h⟩
    have := w.inj hk (by omega) (putEq.mp h).2; omega
  ring := by
    rintro v i hv outside _ _ _ ⟨j,hj,h⟩
    have := w.inj hv (by omega) (putEq.mp h).2; omega

theorem inside (h : w.Guard k t) (lo : t ≤ i) (le : i ≤ k) :
    ∃ s, w.White k t (w.B i s) := by
  by_cases e : i = k
  · subst i; exact ⟨false,h.last _⟩
  · exact ⟨_,h.back i lo (by omega)⟩

theorem nearby (h : w.Guard k t) (hv : v < n) (li : t < i) (hi : i ≤ k)
    (e : Edge (w.g v) (w.g i)) : ∃ s, w.White k t (w.B v s) := by
  by_cases a : v < t ∨ k < v
  · exact ⟨_,h.ring v i hv a li hi e⟩
  · exact w.inside h (by omega) (by omega)

theorem outer (hk : k < n) (h : w.Guard k t) (hv : v < n) (o : v ≤ t ∨ k < v)
    (li : t+1 < i) (hi : i ≤ k) (e : Edge (w.g v) (w.g i)) :
    w.White k t (w.B v (w.c i)) := by
  by_cases a : v = t
  · rw [w.chord (by omega : v+1 < i) (by omega) e]
    exact h.back v (by omega) (by omega)
  · exact h.ring v i hv (by omega) (by omega) hi e

theorem guardRail (hk : k < n) (h : w.Guard k t) (li : t+1 < i) (hi : i ≤ k) :
    w.White k (t+1) (w.A i (w.c i)) := by
  apply w.survives (h.rail i (by omega) hi)
  intro x e
  rcases w.aroundA (by omega) e with rfl|rfl|⟨v,hv,a,rfl⟩
  · obtain ⟨s,b⟩ := w.inside h (by omega : t ≤ i) hi
    exact w.blockB b (by nofun)
  · by_cases last : i = k
    · subst i
      exact w.witness (z:=w.B k (!w.c k)) rfl (by nofun) (h.last _)
    · by_cases same : w.c i = w.c (i+1)
      · have b := h.back i (by omega) (by omega)
        unfold Walk.b at b; rw [← same] at b
        exact w.witness (z:=w.B i (!w.c i)) rfl (by nofun) b
      · have a := h.rail (i+1) (by omega) (by omega)
        rw [other (Ne.symm same)] at a
        exact w.witness (w.Aa (w.step (by omega : i+1 < n)) _) (w.An (by omega) (by omega) (by omega)) a
  · by_cases o : v ≤ t ∨ k < v
    · exact w.witness (z:=w.B v (w.c i)) rfl (by nofun) (w.outer hk h hv o li hi a.sym)
    · exact w.blockA (h.rail v (by omega) (by omega)) (w.An hv (by omega) (w.diff hv (by omega) a.sym))


theorem guardBack (hk : k < n) (h : w.Guard k t) (li : t < i) (hi : i ≤ k)
    (slot : i = k ∨ s = w.b i) : w.White k (t+1) (w.B i s) := by
  have old : w.White k t (w.B i s) := by
    by_cases e : i = k
    · subst i; exact h.last _
    · rw [slot.resolve_left e]; exact h.back i (by omega) (by omega)
  apply w.survives old
  intro x e
  rcases w.aroundB (by omega) e with rfl|rfl|⟨v,hv,a,rfl⟩
  · exact w.blockA (h.rail i li hi) (by nofun)
  · by_cases last : i = k
    · subst i; exact Or.inl (h.last _)
    · by_cases eq : (!s) = w.c i
      · exact w.witness (z:=w.A i (w.c i)) (by rw [eq]; rfl) (by nofun) (h.rail i li hi)
      · have p : i-1+1 = i := by omega
        have b := h.back (i-1) (by omega) (by omega)
        unfold Walk.b at b; rw [p,← other eq] at b
        have a := w.step (by omega : i-1+1 < n)
        rw [p] at a
        exact w.witness (w.Bb a.sym _) (w.Bn (by omega) (by omega) (by omega)) b
  · obtain ⟨s,b⟩ := w.nearby h hv li hi a.sym
    exact w.blockB b (w.Bn hv (by omega) (w.diff hv (by omega) a.sym))

theorem sideSource (hk : k < n) (h : w.Guard k t) (hv : v < n) (hj : j < n)
    (li : t+1 < i) (hi : i ≤ k) (e : Edge (w.g v) (w.g i)) (a : Edge (w.g v) (w.g j)) :
    w.Block k t (w.B j (w.c i)) (w.B v (w.c i)) := by
  have ne := w.diff hj hv a.sym
  by_cases o : j < t ∨ k < j
  · obtain ⟨u,hu,ju,iu,uv⟩ := w.completeSquare hj (by omega) a.sym e (by omega)
    by_cases ou : u ≤ t ∨ k < u
    · exact w.witness (w.Bb ju _) (w.Bn hu hv uv) (w.outer hk h hu ou li hi iu.sym)
    · obtain ⟨s,b⟩ := w.nearby h hj (by omega : t < u) (by omega) ju
      exact w.blockB b (w.Bn hj hv ne)
  · obtain ⟨s,b⟩ := w.inside h (by omega : t ≤ j) (by omega)
    exact w.blockB b (w.Bn hj hv ne)

/-- Maximize over a finite interval without assuming decidability. -/
theorem highest (P : Nat → Prop) {a b : Nat} (pa : P a) (le : a ≤ b) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ P i ∧ ∀ j, i < j → j ≤ b → ¬P j := by
  induction b with
  | zero => exact ⟨a,Nat.le_refl _,le,pa,by intros; omega⟩
  | succ b ih =>
    by_cases e : P (b+1)
    · exact ⟨b+1,le,Nat.le_refl _,e,by intros; omega⟩
    · have h : a ≠ b+1 := by rintro rfl; exact e pa
      obtain ⟨i,ai,ib,pi,top⟩ := ih (by omega)
      refine ⟨i,ai,by omega,pi,?_⟩
      intro j ij jb
      by_cases f : j = b+1
      · rw [f]; exact e
      · exact top j ij (by omega)


theorem findCorner (hk : k < n) (hv : v < n) (o : v ≤ t ∨ k < v)
    (li : t+1 < i) (hi : i < k) (e : Edge (w.g v) (w.g i))
    (top : v ≤ t → ∀ j, i < j → j ≤ k → ¬Edge (w.g v) (w.g j)) :
    ∃ u, u < n ∧ Edge (w.g v) (w.g u) ∧ Edge (w.g (i+1)) (w.g u) ∧ (u < i ∨ k ≤ u) := by
  rcases o with low|up
  · obtain ⟨u,hu,vu,su,ui⟩ :=
      w.completeSquare hv (by omega) e (w.step (by omega)) (by omega)
    refine ⟨u,hu,vu,su,?_⟩
    by_cases lt : u < i
    · exact Or.inl lt
    · by_cases h : k ≤ u
      · exact Or.inr h
      · exact False.elim (top low u (by omega) (by omega) vu)
  · have a := w.step (by omega : v-1+1 < n)
    rw [show v-1+1 = v by omega] at a
    exact ⟨v-1,by omega,a.sym,w.mirror (by omega) hv e.sym,by omega⟩

theorem blockTwin (hk : k < n) (h : w.Guard k t) (hv : v < n) (o : v ≤ t ∨ k < v)
    (li : t+1 < i) (hi : i ≤ k) (e : Edge (w.g v) (w.g i))
    (top : v ≤ t → ∀ j, i < j → j ≤ k → ¬Edge (w.g v) (w.g j)) :
    w.Block k t (w.B v (!w.c i)) (w.B v (w.c i)) := by
  by_cases last : i = k
  · subst i
    exact w.witness (w.Bb e _) (w.Bn hk hv (by omega)) (h.last _)
  by_cases same : w.c (i+1) = w.c i
  · have b := h.back i (by omega) (by omega)
    unfold Walk.b at b; rw [same] at b
    exact w.witness (w.Bb e _) (w.Bn (by omega) hv (by omega)) b
  obtain ⟨u,hu,vu,su,place⟩ := w.findCorner hk hv o li (by omega) e top
  have b : w.White k t (w.B u (w.c (i+1))) := by
    by_cases outside : u < t ∨ k < u
    · exact h.ring u (i+1) hu outside (by omega) (by omega) su.sym
    by_cases endpt : u = k
    · subst u; exact h.last _
    rw [w.chord (by omega : u+1 < i+1) (by omega) su.sym]
    exact h.back u (by omega) (by omega)
  rw [other same] at b
  exact w.witness (w.Bb vu _) (w.Bn hu hv (w.diff hu hv vu.sym)) b

theorem guardRing (hk : k < n) (h : w.Guard k t) (hv : v < n) (o : v ≤ t ∨ k < v)
    (li : t+1 < i) (hi : i ≤ k) (e : Edge (w.g v) (w.g i)) :
    w.White k (t+1) (w.B v (w.c i)) := by
  have choice : ∃ j, t+1 < j ∧ j ≤ k ∧ Edge (w.g v) (w.g j) ∧ w.c i = w.c j ∧
      (v ≤ t → ∀ u, j < u → u ≤ k → ¬ Edge (w.g v) (w.g u)) := by
    rcases o with lo|up
    · obtain ⟨j,ij,jk,a,top⟩ := highest (fun u => Edge (w.g v) (w.g u)) e hi
      exact ⟨j,by omega,jk,a,(w.chord (by omega) (by omega) e).trans
        (w.chord (by omega) (by omega) a).symm,fun _ => top⟩
    · exact ⟨i,li,hi,e,rfl,by intro low; omega⟩
  obtain ⟨j,lj,hj,a,eq,top⟩ := choice
  rw [eq]
  apply w.survives (w.outer hk h hv o lj hj a)
  intro x adj
  rcases w.aroundB hv adj with rfl|rfl|⟨u,hu,b,rfl⟩
  · exact w.witness (w.Aa a _) (by nofun) (h.rail j (by omega) hj)
  · exact w.blockTwin hk h hv o lj hj a top
  · exact w.sideSource hk h hv hu lj hj a b


theorem guard (hk : k < n) (le : t ≤ k) : w.Guard k t := by
  induction t with
  | zero => exact w.beginGuard hk
  | succ t ih =>
    have h := ih (by omega)
    exact ⟨fun _ a b => w.guardRail hk h a b,
           fun _ a b => w.guardBack hk h a (by omega) (Or.inr rfl),
           fun _ => w.guardBack hk h le (Nat.le_refl _) (Or.inl rfl),
           fun _ _ a b c d e => w.guardRing hk h a (by omega) c d e⟩

theorem exactTime (hk : k < n) : PathClock.Path.Exact (w.Start k) (k+1) := by
  refine ⟨w.done hk,?_⟩
  intro u hu done
  exact (w.guard hk (by omega : u ≤ k)).last false (done _)

#print axioms exactTime
end Quarter.Walk

