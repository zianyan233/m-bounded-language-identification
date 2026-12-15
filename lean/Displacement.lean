import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Find

/-!
Identification from complete presentations with rank bounds.
Words and stream offsets start at zero. Rank and presentation time start at one.
The bound B can in particular be n ↦ ⌊M n⌋ for any real M ≥ 1.
The flag d is true for injective streams and false for an elapsed clock with repeats.
-/

namespace Displacement

open Finset
open scoped Classical

abbrev Language := Set ℕ
abbrev Stream := ℕ → ℕ
abbrev Family := ℕ → Language
abbrev Rule := ℕ → Stream → ℕ

structure Budget where
  f : ℕ → ℕ
  mono : Monotone f
  ample : ∀ n, n ≤ f n

noncomputable def rank (L : Language) (a : ℕ) : ℕ :=
  ((range (a+1)).filter (· ∈ L)).card

def low (B : Budget) (L : Language) (n : ℕ) : Language :=
  {a | a ∈ L ∧ rank L a ≤ B.f n}

def seen (x : Stream) (n : ℕ) := (range n).image x

def free (d : Bool) (S : Finset ℕ) (a : ℕ) := d = true → a ∉ S

def Agree (n : ℕ) (x y : Stream) := ∀ t < n, x t = y t

def Causal (A : Rule) := ∀ n x y, Agree n x y → A n x = A n y

def Text (B : Budget) (d : Bool) (L : Language) (x : Stream) : Prop :=
  (∀ t, x t ∈ L) ∧ (∀ a ∈ L, ∃ t, x t = a) ∧
  (∀ t, free d (seen x t) (x t)) ∧
  ∃ b, ∀ t ≥ b, x t ∈ low B L (t+1)

noncomputable def rep (C : Family) (i : ℕ) :=
  Nat.find (show ∃ j, C j = C i from ⟨i,rfl⟩)

def Success (B : Budget) (d : Bool) (C : Family) (A : Rule) : Prop :=
  ∀ i x, Text B d (C i) x → ∃ b, ∀ n ≥ b, A n x = rep C i

/-- At offset m, any m blocked words still leave an eligible word in K
when fresh examples are required. With repeats the blocks have no effect. -/
def Room (B : Budget) (d : Bool) (L K : Language) (m : ℕ) : Prop :=
  ∀ S : Finset ℕ, S.card ≤ m → ∃ a ∈ K, a ∈ low B L (m+1) ∧ free d S a

def Fits (B : Budget) (d : Bool) (L K : Language) :=
  ∀ m, Room B d L K m

def Tales (B : Budget) (d : Bool) (C : Family) :=
  ∀ i, ∃ T : Finset ℕ, ↑T ⊆ C i ∧
    ∀ j, ↑T ⊆ C j → C j ⊆ C i → Fits B d (C i) (C j) → C i = C j

variable {B : Budget} {d : Bool} {L K : Language} {x y : Stream} {n m a : ℕ}
  {C : Family} {A : Rule}

theorem rep_eq (C : Family) (i : ℕ) : C (rep C i) = C i :=
  Nat.find_spec (show ∃ j, C j = C i from ⟨i,rfl⟩)

theorem rank_le (L : Language) (a : ℕ) : rank L a ≤ a+1 := by
  unfold rank
  exact (card_le_card (filter_subset ..)).trans_eq (card_range _)

theorem rank_mono (h : K ⊆ L) (a : ℕ) : rank K a ≤ rank L a := by
  apply card_le_card
  intro b hb
  obtain ⟨u,v⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨u,h v⟩

theorem low_mono (h : n ≤ m) : low B L n ⊆ low B L m :=
  fun _ ha => ⟨ha.1, ha.2.trans (B.mono h)⟩

theorem mem_seen : a ∈ seen x n ↔ ∃ i < n, x i = a := by
  simp [seen]

theorem seen_mono (x : Stream) (h : n ≤ m) : seen x n ⊆ seen x m :=
  image_mono x (range_mono h)

theorem seen_eq (h : Agree n x y) : seen x n = seen y n := by
  ext a
  simp only [mem_seen]
  exact ⟨fun ⟨t,ht,e⟩ => ⟨t,ht,(h t ht).symm.trans e⟩,
    fun ⟨t,ht,e⟩ => ⟨t,ht,(h t ht).trans e⟩⟩

theorem seen_size (x : Stream) (n : ℕ) : (seen x n).card ≤ n :=
  card_image_le.trans_eq (card_range _)

theorem seen_full (h : ∀ t, free true (seen x t) (x t)) (n : ℕ) :
    (seen x n).card = n := by
  have hi : Function.Injective x := by
    intro i j e
    rcases lt_trichotomy i j with l | l | l
    · exact False.elim (h j rfl (mem_seen.mpr ⟨i,l,e⟩))
    · exact l
    · exact False.elim (h i rfl (mem_seen.mpr ⟨j,l,e.symm⟩))
  exact (card_image_of_injOn hi.injOn).trans (card_range _)

theorem observed (cov : ∀ a ∈ L, ∃ t, x t = a) (T : Finset ℕ) (h : ↑T ⊆ L) :
    ∃ b, ∀ n ≥ b, T ⊆ seen x n := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ => empty_subset _⟩
  | @insert a T _ ih =>
    obtain ⟨t,ht⟩ := cov a (h (show a ∈ insert a T by simp))
    obtain ⟨b,hb⟩ := ih (fun z hz => h (mem_insert_of_mem hz))
    exact ⟨max b (t+1), fun n hn => insert_subset (mem_seen.mpr ⟨t,by omega,ht⟩)
      (hb n (by omega))⟩

/-- The least missing word after blocking at most m words has rank at most m+1. -/
theorem next_word (inf : L.Infinite) (S : Finset ℕ) :
    ∃ a ∈ L, rank L a ≤ S.card + 1 ∧ a ∉ S := by
  have e : ∃ a, a ∈ L ∧ a ∉ S := inf.exists_notMem_finset S
  let a := Nat.find e
  have ha : a ∈ L ∧ a ∉ S := Nat.find_spec e
  refine ⟨a,ha.1,?_,ha.2⟩
  have sub : (range (a+1)).filter (· ∈ L) ⊆ insert a S := by
    intro b hb
    obtain ⟨u,v⟩ := mem_filter.mp hb
    have le := mem_range.mp u
    by_cases eq : b = a
    · exact mem_insert.mpr (.inl eq)
    · apply mem_insert_of_mem
      by_contra bad
      exact Nat.find_min e (show b < a by omega) ⟨v,bad⟩
  exact (card_le_card sub).trans_eq (card_insert_of_notMem ha.2)

theorem self_fits (B : Budget) (d : Bool) (inf : L.Infinite) : Fits B d L L := by
  intro m S hs
  obtain ⟨a,ha,r,u⟩ := next_word inf S
  exact ⟨a,ha,⟨ha,r.trans ((Nat.succ_le_succ hs).trans (B.ample _))⟩,fun _ => u⟩

theorem supply (B : Budget) (inf : L.Infinite) (n : ℕ) :
    ∃ T : Finset ℕ, T.card = n ∧ ↑T ⊆ low B L n := by
  induction n with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨T,e,h⟩ := ih
    obtain ⟨a,ha,r,u⟩ := next_word inf T
    refine ⟨insert a T, by rw [card_insert_of_notMem u,e], ?_⟩
    intro b hb
    rcases mem_insert.mp hb with rfl | v
    · exact ⟨ha, r.trans (by rw [e]; exact B.ample _)⟩
    · exact low_mono (Nat.le_succ n) (h v)

theorem enough (T : Finset ℕ) (sz : m < T.card)
    (sub : ↑T ⊆ K) (lo : ↑T ⊆ low B L (m+1)) : Room B d L K m := by
  intro S hs
  obtain ⟨a,ha,u⟩ := exists_mem_notMem_of_card_lt_card (hs.trans_lt sz)
  exact ⟨a,sub ha,lo ha,fun _ => u⟩

theorem room_mono {U V : Language} (h : U ⊆ V) (r : Room B d L U m) :
    Room B d L V m := by
  intro S hs
  obtain ⟨a,u,v⟩ := r S hs
  exact ⟨a,h u,v⟩

/-- A finite conjunction of eventual tests is eventual. -/
theorem finite_delay {P : ℕ → ℕ → Prop} (k : ℕ)
    (h : ∀ j < k, ∃ b, ∀ n ≥ b, P j n) :
    ∃ b, ∀ n ≥ b, ∀ j < k, P j n := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨c,hc⟩ := h k (by omega)
    refine ⟨max b c, fun n hn j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
    · exact hc n (by omega)
    · exact hb n (by omega) j lt

theorem prefix_low (h : Text B d L x) :
    ∃ b, ∀ n ≥ b, ↑(seen x n) ⊆ low B L n := by
  obtain ⟨k,hk⟩ := h.2.2.2
  obtain ⟨b,hb⟩ := finite_delay (P := fun j n => x j ∈ low B L n) k
    (fun j _ => ⟨rank L (x j), fun n hn => ⟨h.1 j, hn.trans (B.ample n)⟩⟩)
  refine ⟨b, fun n hn a ha => ?_⟩
  obtain ⟨t,ht,rfl⟩ := mem_seen.mp ha
  by_cases e : t < k
  · exact hb n hn t e
  · exact low_mono ht (hk t (by omega))

/-- Each early test can be repaired using later observations. All sufficiently
late tests already pass at the round of their introduction. -/
theorem repair (h : Text B d L x) (inf : L.Infinite) :
    ∃ b, ∀ n ≥ b, ∀ m < n, Room B d L ↑(seen x n) m := by
  obtain ⟨k,hk⟩ := prefix_low h
  have early : ∀ m < k, ∃ b, ∀ n ≥ b, Room B d L ↑(seen x n) m := by
    intro m _
    obtain ⟨T,e,lo⟩ := supply B inf (m+1)
    obtain ⟨b,hb⟩ := observed h.2.1 T (fun _ u => (lo u).1)
    exact ⟨b, fun n hn => enough T (by omega) (coe_subset.mpr (hb n hn)) lo⟩
  obtain ⟨b,hb⟩ := finite_delay k early
  refine ⟨b, fun n hn m hm => ?_⟩
  by_cases small : m < k
  · exact hb n hn m small
  have lo := hk (m+1) (by omega)
  have sub := seen_mono x (show m+1 ≤ n from hm)
  cases d with
  | true =>
    exact enough (seen x (m+1)) (by rw [seen_full h.2.2.1]; omega) (coe_subset.mpr sub) lo
  | false =>
    have u : x 0 ∈ seen x (m+1) := mem_seen.mpr ⟨0,by omega,rfl⟩
    exact fun _ _ => ⟨x 0, sub u, lo u, by simp [free]⟩

def Pass (B : Budget) (d : Bool) (L : Language) (T O : Finset ℕ) (n : ℕ) : Prop :=
  T ⊆ O ∧ ↑O ⊆ L ∧ ∀ m < n, Room B d L ↑O m

theorem observed_sub (h : Text B d K x) (n : ℕ) : ↑(seen x n) ⊆ K := by
  intro a ha
  obtain ⟨t,_,rfl⟩ := mem_seen.mp ha
  exact h.1 t

theorem eventually_pass (h : Text B d L x) (inf : L.Infinite)
    (T : Finset ℕ) (ht : ↑T ⊆ L) :
    ∃ b, ∀ n ≥ b, Pass B d L T (seen x n) n := by
  obtain ⟨b,hb⟩ := observed h.2.1 T ht
  obtain ⟨c,hc⟩ := repair h inf
  exact ⟨max b c, fun n hn => ⟨hb n (by omega), observed_sub h n, hc n (by omega)⟩⟩

theorem recurring (h : Text B d K x) (T : Finset ℕ)
    (often : ∀ b, ∃ n ≥ b, Pass B d L T (seen x n) n) :
    ↑T ⊆ K ∧ K ⊆ L ∧ Fits B d L K := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨n,_,p⟩ := often 0
    exact fun _ u => observed_sub h n (p.1 u)
  · intro a ha
    obtain ⟨t,e⟩ := h.2.1 a ha
    obtain ⟨n,hn,p⟩ := often (t+1)
    exact p.2.1 (mem_seen.mpr ⟨t,hn,e⟩)
  · intro m
    obtain ⟨n,hn,p⟩ := often (m+1)
    exact room_mono (observed_sub h n) (p.2.2 m hn)

noncomputable def pick (P : ℕ → Prop) :=
  if h : ∃ i, P i then Nat.find h else 0

theorem pick_eq {P : ℕ → Prop} {i : ℕ} (p : P i) (e : ∀ j < i, ¬ P j) :
    pick P = i := by
  have u : ∃ j, P j := ⟨i,p⟩
  rw [pick, dif_pos u]
  exact le_antisymm (Nat.find_min' u p) (le_of_not_gt (fun l => e _ l (Nat.find_spec u)))

noncomputable def learner (B : Budget) (d : Bool) (C : Family) (T : ℕ → Finset ℕ) :
    Rule := fun n x => pick fun i => i ≤ n ∧ Pass B d (C i) (T i) (seen x n) n

theorem sufficiency (inf : ∀ i, (C i).Infinite) (tt : Tales B d C) :
    ∃ A, Causal A ∧ Success B d C A := by
  choose T sub sep using fun i => tt i
  refine ⟨learner B d C T, ?_, ?_⟩
  · intro n x y h
    unfold learner
    rw [seen_eq h]
  intro i x h
  have hr : Text B d (C (rep C i)) x := by rwa [rep_eq C i]
  obtain ⟨b,hb⟩ := eventually_pass hr (inf _) (T _) (sub _)
  have gone : ∀ j < rep C i, ∃ k, ∀ n ≥ k, ¬ Pass B d (C j) (T j) (seen x n) n := by
    intro j hj
    by_contra! bad
    obtain ⟨u,v,w⟩ := recurring h (T j) bad
    have e := sep j i u v w
    exact Nat.find_min (show ∃ j, C j = C i from ⟨i,rfl⟩) hj e
  obtain ⟨k,hk⟩ := finite_delay (rep C i) gone
  refine ⟨max (rep C i) (max b k), fun n hn => ?_⟩
  apply pick_eq
  · exact ⟨by omega, hb _ (by omega)⟩
  · exact fun j hj p => hk n (by omega) j hj p.2

/-! Necessity. A history stores an arbitrary unused tail. Causality guarantees
that only its indicated prefix can affect a prediction. -/

structure Hist where
  len : ℕ
  seq : Stream

def Ext (p q : Hist) := p.len ≤ q.len ∧ Agree p.len p.seq q.seq

def Inside (K : Language) (p : Hist) := ↑(seen p.seq p.len) ⊆ K

def Valid (B : Budget) (d : Bool) (L : Language) (p : Hist) :=
  ∀ t < p.len, p.seq t ∈ low B L (t+1) ∧ free d (seen p.seq t) (p.seq t)

def put (p : Hist) (a : ℕ) : Hist :=
  ⟨p.len + 1, fun t => if t = p.len then a else p.seq t⟩

variable {p q r : Hist}

theorem Ext.trans (h : Ext p q) (g : Ext q r) : Ext p r :=
  ⟨h.1.trans g.1, fun t ht => (h.2 t ht).trans (g.2 t (ht.trans_le h.1))⟩

theorem Ext.incl (h : Ext p q) : seen p.seq p.len ⊆ seen q.seq q.len := by
  rw [seen_eq h.2]
  exact seen_mono _ h.1

theorem put_ext (p : Hist) (a : ℕ) : Ext p (put p a) := by
  exact ⟨Nat.le_succ _, fun t ht => by simp [put, Nat.ne_of_lt ht]⟩

theorem put_last (p : Hist) (a : ℕ) : a ∈ seen (put p a).seq (put p a).len :=
  mem_seen.mpr ⟨p.len, Nat.lt_succ_self _, by simp [put]⟩

theorem put_inside (h : Inside K p) (u : a ∈ K) : Inside K (put p a) := by
  intro b hb
  obtain ⟨t,ht,rfl⟩ := mem_seen.mp hb
  change t < p.len+1 at ht
  by_cases e : t = p.len
  · simpa [put,e] using u
  · simpa [put,e] using h (mem_seen.mpr ⟨t,by omega,rfl⟩)

theorem step_change (ag : Agree n x y) (ht : m < n)
    (s : x m ∈ low B L (m+1) ∧ free d (seen x m) (x m)) :
    y m ∈ low B L (m+1) ∧ free d (seen y m) (y m) := by
  have eg : Agree m x y := fun j hj => ag j (hj.trans ht)
  rwa [← ag m ht, ← seen_eq eg]

theorem put_valid (h : Valid B d L p) (u : a ∈ low B L (p.len+1))
    (v : free d (seen p.seq p.len) a) : Valid B d L (put p a) := by
  intro t ht
  change t < p.len + 1 at ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | lt
  · rw [← seen_eq (put_ext p a).2]
    simpa [put] using And.intro u v
  · exact step_change (put_ext p a).2 lt (h t lt)

theorem grow (fit : Fits B d L K) (h : Valid B d L p) (u : Inside K p) (n : ℕ) :
    ∃ q, Ext p q ∧ n ≤ q.len ∧ Valid B d L q ∧ Inside K q := by
  induction n with
  | zero => exact ⟨p,⟨le_rfl,fun _ _ => rfl⟩,Nat.zero_le _,h,u⟩
  | succ n ih =>
    obtain ⟨q,e,l,v,w⟩ := ih
    obtain ⟨a,ha,lo,fr⟩ := fit q.len _ (seen_size q.seq q.len)
    exact ⟨put q a,e.trans (put_ext q a),Nat.succ_le_succ l,
      put_valid v lo fr, put_inside w ha⟩

/-- Wait until the deadline permits word a. No fairness hypothesis is needed
on the choices used for padding. -/
theorem visit (fit : Fits B d L K) (sub : K ⊆ L)
    (h : Valid B d L p) (u : Inside K p) (a : ℕ) :
    ∃ q, Ext p q ∧ p.len < q.len ∧ Valid B d L q ∧ Inside K q ∧
      (a ∈ K → a ∈ seen q.seq q.len) := by
  obtain ⟨q,e,l,v,w⟩ := grow fit h u (max (p.len+1) a)
  by_cases hit : a ∈ K → a ∈ seen q.seq q.len
  · exact ⟨q,e,by omega,v,w,hit⟩
  push Not at hit
  have lo : a ∈ low B L (q.len+1) :=
    ⟨sub hit.1,(rank_le L _).trans ((Nat.succ_le_succ (le_of_max_le_right l)).trans
      (B.ample _))⟩
  exact ⟨put q a,e.trans (put_ext q a),Nat.lt_succ_of_le e.1,
    put_valid v lo (fun _ => hit.2),put_inside w hit.1,fun _ => put_last _ _⟩

/-- Fusion of an increasing sequence of histories, including a cofinal
checkpoint for each requirement. -/
theorem fusion (P : Hist → Prop) (Q : ℕ → Hist → Prop) (hp : P p)
    (next : ∀ k r, P r → ∃ s, P s ∧ Ext r s ∧ r.len < s.len ∧ Q k s) :
    ∃ x : Stream, ∀ k, ∃ s, P s ∧ k < s.len ∧ Agree s.len s.seq x ∧ Q k s := by
  have step : ∀ k (r : {u // P u}), ∃ s : {u // P u},
      Ext r.val s.val ∧ r.val.len < s.val.len ∧ Q k s.val := by
    intro k r
    obtain ⟨s,v,e,l,w⟩ := next k r.val r.property
    exact ⟨⟨s,v⟩,e,l,w⟩
  choose f hf using step
  let D : ℕ → {u // P u} := Nat.rec ⟨p,hp⟩ f
  have link (k : ℕ) : Ext (D k).val (D (k+1)).val ∧
      (D k).val.len < (D (k+1)).val.len ∧ Q k (D (k+1)).val := hf k (D k)
  have chain : ∀ i j, i ≤ j → Ext (D i).val (D j).val := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact ⟨le_rfl, fun _ _ => rfl⟩
    | succ n _ ih => exact ih.trans (link n).1
  have long (k : ℕ) : k ≤ (D k).val.len := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact lt_of_le_of_lt ih (link k).2.1
  refine ⟨fun t => (D (t+1)).val.seq t, fun k =>
    ⟨(D (k+1)).val,(D (k+1)).property,long (k+1),?_,(link k).2.2⟩⟩
  intro t ht
  rcases le_total (k+1) (t+1) with l | l
  · exact (chain _ _ l).2 t ht
  · exact ((chain _ _ l).2 t (long (t+1))).symm

theorem continuation (fit : Fits B d L K) (sub : K ⊆ L)
    (h : Valid B d L p) (u : Inside K p) :
    ∃ x : Stream, Agree p.len p.seq x ∧ Text B d K x ∧
      ∀ n, Valid B d L ⟨n,x⟩ := by
  let P := fun s => Ext p s ∧ Valid B d L s ∧ Inside K s
  let Q := fun k (s : Hist) => k ∈ K → k ∈ seen s.seq s.len
  have hp : P p := ⟨⟨le_rfl,fun _ _ => rfl⟩,h,u⟩
  have step : ∀ k r, P r → ∃ s, P s ∧ Ext r s ∧ r.len < s.len ∧ Q k s := by
    rintro k r ⟨e,v,w⟩
    obtain ⟨s,g,l,v',w',a⟩ := visit fit sub v w k
    exact ⟨s,⟨e.trans g,v',w'⟩,g,l,a⟩
  obtain ⟨x,hx⟩ := fusion P Q hp step
  have all (t : ℕ) : x t ∈ K ∧ x t ∈ low B L (t+1) ∧ free d (seen x t) (x t) := by
    obtain ⟨s,⟨_,v,w⟩,l,g,_⟩ := hx t
    exact ⟨w (mem_seen.mpr ⟨t,l,g t l⟩),step_change g l (v t l)⟩
  refine ⟨x,?_,⟨fun t => (all t).1,?_,fun t => (all t).2.2,
    0, fun t _ => ⟨(all t).1,(rank_mono sub _).trans (all t).2.1.2⟩⟩,
    fun n t _ => (all t).2⟩
  · obtain ⟨s,⟨e,_,_⟩,_,g,_⟩ := hx 0
    exact fun t ht => (e.2 t ht).trans (g t (ht.trans_le e.1))
  · intro k hk
    obtain ⟨s,_,_,g,w⟩ := hx k
    obtain ⟨t,lt,eq⟩ := mem_seen.mp (w hk)
    exact ⟨t,(g t lt).symm.trans eq⟩

theorem Valid.inside (v : Valid B d L p) : Inside L p := by
  intro a ha
  obtain ⟨t,l,rfl⟩ := mem_seen.mp ha
  exact (v t l).1.1

/-- A successful causal learner has a finite prefix locking all continuations
that satisfy the bound starting at the first step. -/
theorem locking (inf : L.Infinite) (ca : Causal A) (i : ℕ)
    (win : ∀ x, Text B d L x → ∃ b, ∀ n ≥ b, A n x = i) :
    ∃ p, Valid B d L p ∧
      ∀ q, Ext p q → Valid B d L q → A q.len q.seq = i := by
  by_contra! bad
  let Q := fun k (s : Hist) =>
    (k ∈ L → k ∈ seen s.seq s.len) ∧ A s.len s.seq ≠ i
  have step : ∀ k r, Valid B d L r →
      ∃ s, Valid B d L s ∧ Ext r s ∧ r.len < s.len ∧ Q k s := by
    intro k r v
    obtain ⟨p,e,l,w,_,hit⟩ := visit (self_fits B d inf) (Set.Subset.refl L) v v.inside k
    obtain ⟨s,g,u,wrong⟩ := bad p w
    exact ⟨s,u,e.trans g,l.trans_le g.1,fun hk => g.incl (hit hk),wrong⟩
  have empty : Valid B d L ⟨0,fun _ => 0⟩ := fun _ h => False.elim (Nat.not_lt_zero _ h)
  obtain ⟨x,hx⟩ := fusion _ Q empty step
  have all (t : ℕ) : x t ∈ low B L (t+1) ∧ free d (seen x t) (x t) := by
    obtain ⟨s,v,l,g,_⟩ := hx t
    exact step_change g l (v t l)
  have cov : ∀ k ∈ L, ∃ t, x t = k := by
    intro k hk
    obtain ⟨s,_,_,g,hq⟩ := hx k
    obtain ⟨t,l,eq⟩ := mem_seen.mp (hq.1 hk)
    exact ⟨t,(g t l).symm.trans eq⟩
  obtain ⟨b,hb⟩ := win x ⟨fun t => (all t).1.1,cov,fun t => (all t).2,
    0,fun t _ => (all t).1⟩
  obtain ⟨s,_,l,g,hq⟩ := hx b
  exact hq.2 ((ca s.len _ _ g).trans (hb _ l.le))

theorem necessity (inf : ∀ i, (C i).Infinite) (ca : Causal A) (win : Success B d C A) :
    Tales B d C := by
  intro i
  obtain ⟨p,v,lock⟩ := locking (inf i) ca (rep C i) (win i)
  refine ⟨seen p.seq p.len,v.inside,?_⟩
  intro j sub inc fit
  obtain ⟨x,g,h,val⟩ := continuation fit inc v sub
  obtain ⟨b,hb⟩ := win j x h
  let n := max b p.len
  have e : Ext p ⟨n,x⟩ := ⟨le_max_right ..,g⟩
  have eq : rep C i = rep C j := (lock _ e (val n)).symm.trans (hb n (le_max_left ..))
  exact (rep_eq C i).symm.trans ((congrArg C eq).trans (rep_eq C j))

theorem characterization (B : Budget) (d : Bool) (C : Family)
    (inf : ∀ i, (C i).Infinite) :
    (∃ A, Causal A ∧ Success B d C A) ↔ Tales B d C :=
  ⟨fun ⟨_,ca,win⟩ => necessity inf ca win, sufficiency inf⟩

/-- The blocking formulation is exactly the numerical prefix test. -/
theorem room_iff (B : Budget) (L K : Language) (m : ℕ) :
    Room B true L K m ↔
      ∃ T : Finset ℕ, T.card = m + 1 ∧ ↑T ⊆ K ∧ ↑T ⊆ low B L (m+1) := by
  constructor
  · intro h
    have aux (k : ℕ) (le : k ≤ m + 1) :
        ∃ T : Finset ℕ, T.card = k ∧ ↑T ⊆ K ∧ ↑T ⊆ low B L (m+1) := by
      induction k with
      | zero => exact ⟨∅,rfl,by simp,by simp⟩
      | succ k ih =>
        obtain ⟨T,e,u,v⟩ := ih (by omega)
        obtain ⟨a,ha,r,f⟩ := h T (by omega)
        refine ⟨insert a T, by rw [card_insert_of_notMem (f rfl),e],?_,?_⟩
        · intro b hb
          rcases mem_insert.mp hb with rfl | w
          · exact ha
          · exact u w
        · intro b hb
          rcases mem_insert.mp hb with rfl | w
          · exact r
          · exact v w
    exact aux _ le_rfl
  · rintro ⟨T,e,u,v⟩
    exact enough T (by omega) u v

def Ordinary (C : Family) :=
  ∀ i, ∃ T : Finset ℕ, ↑T ⊆ C i ∧ ∀ j, ↑T ⊆ C j → C j ⊆ C i → C i = C j

theorem repeats (B : Budget) (C : Family) (inf : ∀ i, (C i).Infinite) :
    (∃ A, Causal A ∧ Success B false C A) ↔ Ordinary C := by
  rw [characterization B false C inf]
  constructor
  · intro tt i
    obtain ⟨T,u,v⟩ := tt i
    obtain ⟨a,ha,r,_⟩ := next_word (inf i) ∅
    refine ⟨insert a T,?_,?_⟩
    · intro b hb
      rcases mem_insert.mp hb with rfl | w
      · exact ha
      · exact u w
    · intro j sub inc
      apply v j (fun _ w => sub (mem_insert_of_mem w)) inc
      intro m S _
      exact ⟨a,sub (mem_insert_self ..),⟨ha,r.trans ((by simp : (∅ : Finset ℕ).card+1 ≤ m+1).trans
        (B.ample _))⟩,by simp [free]⟩
  · intro tt i
    obtain ⟨T,u,v⟩ := tt i
    exact ⟨T,u,fun j s inc _ => v j s inc⟩

#print axioms Displacement.characterization
#print axioms Displacement.room_iff
#print axioms Displacement.repeats
#print axioms Displacement.sufficiency
#print axioms Displacement.necessity
#print axioms Displacement.locking
#print axioms Displacement.continuation
#print axioms Displacement.repair

end Displacement
