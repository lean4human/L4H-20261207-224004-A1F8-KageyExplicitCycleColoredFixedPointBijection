import Target
import Mathlib.Data.List.Sort
import Mathlib.Tactic

private lemma foldl_max_eq (l : List Nat) (acc : Nat) :
    l.foldl max acc = max acc (l.foldl max 0) := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (max acc a), ih (max 0 a), Nat.zero_max, max_assoc]

private lemma le_leader_of_mem {b : List Nat} {x : Nat} (hx : x ∈ b) :
    x ≤ Kagey53.leader b := by
  unfold Kagey53.leader
  induction b with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_max]
    rw [foldl_max_eq]
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact le_max_left _ _
    · exact (ih hxt).trans (le_max_right _ _)

private lemma leader_le_of_forall {b : List Nat} {m : Nat} (h : ∀ x ∈ b, x ≤ m) :
    Kagey53.leader b ≤ m := by
  unfold Kagey53.leader
  induction b with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_max]
    rw [foldl_max_eq]
    exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private lemma leader_mem {b : List Nat} (hb : b ≠ []) : Kagey53.leader b ∈ b := by
  unfold Kagey53.leader
  induction b with
  | nil => exact (hb rfl).elim
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_max]
    rw [foldl_max_eq]
    by_cases ht : t = []
    · subst ht; simp
    · rcases le_total a (t.foldl max 0) with h | h
      · rw [max_eq_right h]; exact List.mem_cons_of_mem a (ih ht)
      · rw [max_eq_left h]; exact List.mem_cons_self

private lemma leader_perm {a b : List Nat} (h : a.Perm b) :
    Kagey53.leader a = Kagey53.leader b := by
  apply Nat.le_antisymm
  · exact leader_le_of_forall fun x hx => le_leader_of_mem (h.subset hx)
  · exact leader_le_of_forall fun x hx => le_leader_of_mem (h.symm.subset hx)

private lemma shiftLeft_perm (s : Nat) (b : List Nat) :
    (Kagey53.shiftLeft s b).Perm b := by
  unfold Kagey53.shiftLeft
  calc (b.drop s ++ b.take s).Perm (b.take s ++ b.drop s) := List.perm_append_comm
    _ = b := by rw [List.take_append_drop]

private lemma shiftLeft_length (s : Nat) (b : List Nat) :
    (Kagey53.shiftLeft s b).length = b.length :=
  (shiftLeft_perm s b).length_eq

private lemma leader_shiftLeft (s : Nat) (b : List Nat) :
    Kagey53.leader (Kagey53.shiftLeft s b) = Kagey53.leader b :=
  leader_perm (shiftLeft_perm s b)

private lemma shiftLeft_cancel {b : List Nat} {s : Nat} (hs : s < b.length) :
    Kagey53.shiftLeft ((b.length - s) % b.length) (Kagey53.shiftLeft s b) = b := by
  by_cases hs0 : s = 0
  · subst hs0; simp [Kagey53.shiftLeft]
  · have hlt : b.length - s < b.length := by omega
    rw [Nat.mod_eq_of_lt hlt]
    unfold Kagey53.shiftLeft
    have hlen : (b.drop s).length = b.length - s := by simp
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
    have h1 : (b.drop s).drop (b.length - s) = [] := List.drop_eq_nil_of_le (by omega)
    have h2 : (b.drop s).take (b.length - s) = b.drop s := List.take_of_length_le (by omega)
    rw [h1, h2, List.nil_append, List.take_append_drop]

private lemma shiftLeft_idxOf_head {b : List Nat} {x : Nat} (hx : x ∈ b) :
    (Kagey53.shiftLeft (b.idxOf x) b).head? = some x := by
  unfold Kagey53.shiftLeft
  have hlt : b.idxOf x < b.length := List.idxOf_lt_length_iff.mpr hx
  have hne : b.drop (b.idxOf x) ≠ [] := by simp; omega
  rw [List.head?_append_of_ne_nil _ hne]
  rw [List.head?_drop, List.getElem?_eq_getElem hlt, List.getElem_idxOf]

private lemma idxOf_shiftLeft_of_head {b : List Nat} {x : Nat} {s : Nat}
    (hnd : b.Nodup) (hhead : b.head? = some x) (hs : s < b.length) :
    (Kagey53.shiftLeft s b).idxOf x = (b.length - s) % b.length := by
  cases b with
  | nil => simp at hs
  | cons a t =>
    simp at hhead; subst hhead
    by_cases hs0 : s = 0
    · subst hs0; simp [Kagey53.shiftLeft]
    · have hlt : (a :: t).length - s < (a :: t).length := by omega
      rw [Nat.mod_eq_of_lt hlt]
      unfold Kagey53.shiftLeft
      have hnd' := List.nodup_cons.mp hnd
      have ha_not_drop : a ∉ (a :: t).drop s := by
        cases s with
        | zero => contradiction
        | succ s' =>
          simp only [List.drop_succ_cons]
          exact fun h => hnd'.1 (List.mem_of_mem_drop h)
      rw [List.idxOf_append_of_notMem ha_not_drop]
      have hidx : ((a :: t).take s).idxOf a = 0 := by
        cases s with
        | zero => contradiction
        | succ s' => simp
      rw [hidx]; simp

private lemma perm_flatten_map_shiftLeft (bs : List (List Nat)) (f : List Nat → Nat) :
    (bs.map fun b => Kagey53.shiftLeft (f b) b).flatten.Perm bs.flatten := by
  induction bs with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.flatten_cons]
    exact (shiftLeft_perm (f b) b).append ih

private lemma blocksOf_length (k n : Nat) (w : List Nat) :
    (Kagey53.blocksOf k n w).length = n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp [Kagey53.blocksOf, ih]

private lemma blocksOf_flatten {k n : Nat} {w : List Nat} (hw : w.length = k * n) :
    (Kagey53.blocksOf k n w).flatten = w := by
  induction n generalizing w with
  | zero =>
    simp at hw
    cases w with
    | nil => rfl
    | cons _ _ => simp at hw
  | succ n ih =>
    simp only [Kagey53.blocksOf, List.splitAt_eq, List.flatten_cons]
    have hdrop : (w.drop k).length = k * n := by
      simp [hw, Nat.mul_succ]
    rw [ih hdrop, List.take_append_drop]

private lemma blocksOf_mem_length {k n : Nat} {w : List Nat} (hw : w.length = k * n)
    {b : List Nat} (hb : b ∈ Kagey53.blocksOf k n w) : b.length = k := by
  induction n generalizing w with
  | zero => simp [Kagey53.blocksOf] at hb
  | succ n ih =>
    simp only [Kagey53.blocksOf, List.splitAt_eq, List.mem_cons] at hb
    rcases hb with rfl | hb
    · have hk_le : k ≤ w.length := by rw [hw, Nat.mul_succ]; omega
      simp [hk_le]
    · exact ih (by simp [hw, Nat.mul_succ]) hb

private lemma blocksOf_append {k n : Nat} {b rest : List Nat} (hb : b.length = k) :
    Kagey53.blocksOf k (n + 1) (b ++ rest) = b :: Kagey53.blocksOf k n rest := by
  simp [Kagey53.blocksOf, List.splitAt_eq, hb]

private lemma nodup_map_leader_of_nodup_flatten {bs : List (List Nat)}
    (hnd : bs.flatten.Nodup) (hne : ∀ b ∈ bs, b ≠ []) :
    (bs.map Kagey53.leader).Nodup := by
  induction bs with
  | nil => simp
  | cons b t ih =>
    simp only [List.flatten_cons, List.nodup_append] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2.1 (fun x hx => hne x (List.mem_cons_of_mem b hx))⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b', hb', heq⟩
    have h1 : Kagey53.leader b ∈ b := leader_mem (hne b List.mem_cons_self)
    have h2 : Kagey53.leader b ∈ t.flatten := by
      rw [← heq]
      exact List.mem_flatten.mpr ⟨b', hb', leader_mem (hne b' (List.mem_cons_of_mem b hb'))⟩
    exact hnd.2.2 _ h1 _ h2 rfl

private lemma mergeSort_strict_of_nodup {α : Type*} (f : α → Nat) (l : List α)
    (hnd : (l.map f).Nodup) :
    ((l.mergeSort (fun x y => decide (f x ≤ f y))).map f).Pairwise (· < ·) := by
  have hsorted : (l.mergeSort (fun x y => decide (f x ≤ f y))).Pairwise (fun x y => f x ≤ f y) := by
    have hp := List.pairwise_mergeSort (le := fun x y => decide (f x ≤ f y))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at *; omega)
      (by intro a b; by_cases h : f a ≤ f b <;> simp [h]; omega) l
    exact hp.imp (by intro a b h; exact of_decide_eq_true h)
  have hperm : (l.mergeSort (fun x y => decide (f x ≤ f y))).Perm l := List.mergeSort_perm l _
  have hnd' : ((l.mergeSort (fun x y => decide (f x ≤ f y))).map f).Nodup :=
    (hperm.map f).nodup_iff.mpr hnd
  rw [List.pairwise_map]
  rw [List.Nodup, List.pairwise_map] at hnd'
  exact (hsorted.and hnd').imp fun h => Nat.lt_of_le_of_ne h.1 h.2

private lemma countP_lt_of_strict {l : List Nat} (h : l.Pairwise (· < ·)) (i : Nat) (hi : i < l.length) :
    l.countP (fun x => decide (x < l[i])) = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.countP_cons, decide_eq_true_eq, lt_self_iff_false,
        ↓reduceIte, Nat.add_zero]
      rw [List.countP_eq_zero]
      intro x hx
      have hax : a < x := (List.pairwise_cons.mp h).1 x hx
      simp; omega
    | succ i =>
      have hi' : i < t.length := by simpa using hi
      simp only [List.getElem_cons_succ, List.countP_cons, decide_eq_true_eq]
      have hat : a < t[i]'hi' := (List.pairwise_cons.mp h).1 _ (List.getElem_mem hi')
      rw [ite_eq_left_of_eq_true _ _ (eq_true hat), ih (List.pairwise_cons.mp h).2 i hi']

private lemma ranks_perm_range {l : List Nat} (hnd : l.Nodup) :
    (l.map fun x => l.countP (fun y => decide (y < x))).Perm (List.range l.length) := by
  let s := l.mergeSort (fun x y => decide (x ≤ y))
  have hperm : s.Perm l := List.mergeSort_perm l _
  have hstrict : s.Pairwise (· < ·) := by
    have h := mergeSort_strict_of_nodup id l (by simpa using hnd)
    simpa [s] using h
  have h1 : (l.map fun x => l.countP (fun y => decide (y < x))).Perm
      (s.map fun x => s.countP (fun y => decide (y < x))) := by
    have hcongr : ∀ x, l.countP (fun y => decide (y < x)) = s.countP (fun y => decide (y < x)) :=
      fun x => hperm.symm.countP_eq _
    simp_rw [hcongr]
    exact hperm.symm.map _
  have h2 : (s.map fun x => s.countP (fun y => decide (y < x))) = List.range s.length := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      exact countP_lt_of_strict hstrict i (by simpa using hi1)
  rw [h2, hperm.length_eq] at h1
  exact h1

private lemma mergeSort_getElem_rank {α : Type*} (f : α → Nat) (l : List α)
    (hnd : (l.map f).Nodup) {x : α} (hx : x ∈ l) :
    let s := l.mergeSort (fun a b => decide (f a ≤ f b))
    let r := l.countP (fun y => decide (f y < f x))
    ∃ hr : r < s.length, s[r]'hr = x := by
  intro s r
  have hperm : s.Perm l := List.mergeSort_perm l _
  have hxs : x ∈ s := hperm.symm.subset hx
  obtain ⟨j, hj, hxj⟩ := List.mem_iff_getElem.mp hxs
  have hstrict : (s.map f).Pairwise (· < ·) := mergeSort_strict_of_nodup f l hnd
  have hrj : r = j := by
    change l.countP (fun y => decide (f y < f x)) = j
    rw [← hperm.countP_eq, ← hxj]
    have hc : s.countP (fun y => decide (f y < f (s[j]'hj))) =
        (s.map f).countP (fun z => decide (z < (s.map f)[j]'(by simpa using hj))) := by
      rw [List.countP_map]; simp [Function.comp_def]
    rw [hc]
    exact countP_lt_of_strict hstrict j (by simpa using hj)
  exact ⟨hrj ▸ hj, by simp [hrj, hxj]⟩

private lemma eq_of_perm_strict_map {α : Type*} (f : α → Nat) {l1 l2 : List α}
    (hperm : l1.Perm l2) (h1 : (l1.map f).Pairwise (· < ·)) (h2 : (l2.map f).Pairwise (· < ·)) :
    l1 = l2 := by
  induction l1 generalizing l2 with
  | nil => exact (List.perm_nil.mp hperm.symm).symm
  | cons a t1 ih =>
    cases l2 with
    | nil => exact False.elim (List.not_mem_nil (hperm.subset List.mem_cons_self))
    | cons b t2 =>
      have hab : a = b := by
        by_contra hne
        have ha2 : a ∈ t2 := by
          rcases List.mem_cons.mp (hperm.subset List.mem_cons_self) with rfl | h
          · exact (hne rfl).elim
          · exact h
        have hb1 : b ∈ t1 := by
          rcases List.mem_cons.mp (hperm.symm.subset List.mem_cons_self) with rfl | h
          · exact (hne rfl).elim
          · exact h
        have hlt1 : f a < f b := (List.pairwise_cons.mp (by simpa using h1)).1 (f b) (List.mem_map_of_mem hb1)
        have hlt2 : f b < f a := (List.pairwise_cons.mp (by simpa using h2)).1 (f a) (List.mem_map_of_mem ha2)
        omega
      subst hab
      congr 1
      exact ih ((List.perm_cons a).mp hperm)
        (List.pairwise_cons.mp (by simpa using h1)).2
        (List.pairwise_cons.mp (by simpa using h2)).2

private lemma leaderDistances_length (k p : Nat) (bs : List (List Nat)) :
    (Kagey53.leaderDistances k p bs).length = bs.length := by
  induction bs generalizing p with
  | nil => rfl
  | cons b t ih => simp [Kagey53.leaderDistances, ih]

private lemma leaderDistances_map_fst (k p : Nat) (bs : List (List Nat)) :
    (Kagey53.leaderDistances k p bs).map Prod.fst = bs.map Kagey53.leader := by
  induction bs generalizing p with
  | nil => rfl
  | cons b t ih => simp [Kagey53.leaderDistances, ih]

private structure CanonicalBlocks (k n : Nat) (δ : List (List Nat)) : Prop where
  len : δ.length = n
  block_len : ∀ b ∈ δ, b.length = k
  flat_perm : δ.flatten.Perm (List.range (k * n))
  head_leader : ∀ b ∈ δ, b.head? = some (Kagey53.leader b)
  strict_leaders : (δ.map Kagey53.leader).Pairwise (· < ·)

private lemma CanonicalBlocks.nodup_mem {k n : Nat} {δ : List (List Nat)}
    (hδ : CanonicalBlocks k n δ) {b : List Nat} (hb : b ∈ δ) : b.Nodup := by
  have hnd : δ.flatten.Nodup := hδ.flat_perm.nodup_iff.mpr List.nodup_range
  exact (List.nodup_flatten.mp hnd).1 b hb

private lemma encode_spec {k n : Nat} (hk : 0 < k) (π : Kagey53.Word (k * n)) :
    let blocks := Kagey53.blocksOf k n π.val
    let canonicalBlocks := blocks.map fun block =>
      Kagey53.shiftLeft (block.idxOf (Kagey53.leader block)) block
    let δ := canonicalBlocks.mergeSort (fun l r => decide (Kagey53.leader l ≤ Kagey53.leader r))
    let distances := Kagey53.leaderDistances k 0 blocks
    let rankedDistances := distances.mergeSort (fun l r => decide (l.1 ≤ r.1))
    let ranks := distances.map fun (head, _) =>
      distances.countP (fun (entry : Nat × Nat) => decide (entry.1 < head))
    ∃ (hranks : ranks.Perm (List.range n)) (hrl : rankedDistances.length = n),
      Kagey53.encode hk π =
        some (δ, (fun i => ⟨(rankedDistances[i.val]'(hrl.symm ▸ i.isLt)).2 % k, Nat.mod_lt _ hk⟩,
          ⟨ranks, hranks⟩)) ∧
      CanonicalBlocks k n δ := by
  intro blocks canonicalBlocks δ distances rankedDistances ranks
  have hlen_pi : π.val.length = k * n := by
    simpa [List.length_range] using π.property.length_eq
  have hblen : blocks.length = n := blocksOf_length k n π.val
  have hflat : blocks.flatten = π.val := blocksOf_flatten hlen_pi
  have hbmem : ∀ b ∈ blocks, b.length = k := fun b hb => blocksOf_mem_length hlen_pi hb
  have hne : ∀ b ∈ blocks, b ≠ [] := fun b hb => by
    intro h0; have := hbmem b hb; simp [h0] at this; omega
  have hnd_pi : π.val.Nodup := π.property.nodup_iff.mpr List.nodup_range
  have hnd_lead : (blocks.map Kagey53.leader).Nodup :=
    nodup_map_leader_of_nodup_flatten (hflat ▸ hnd_pi) hne
  have hdist_fst : distances.map Prod.fst = blocks.map Kagey53.leader :=
    leaderDistances_map_fst k 0 blocks
  have hdist_len : distances.length = n := by rw [leaderDistances_length, hblen]
  have hranks_eq : ranks = (blocks.map Kagey53.leader).map
      (fun x => (blocks.map Kagey53.leader).countP (fun y => decide (y < x))) := by
    rw [← hdist_fst, List.map_map]
    apply List.map_congr_left
    intro ⟨head, _⟩ _
    simp [List.countP_map, Function.comp_def]
  have hranks_perm : ranks.Perm (List.range n) := by
    rw [hranks_eq]
    have h := ranks_perm_range hnd_lead
    simpa [hblen] using h
  have hasWord : Kagey53.asWord n ranks = some ⟨ranks, hranks_perm⟩ := by
    simp [Kagey53.asWord, hranks_perm]
  have hrank_len : rankedDistances.length = n := by
    rw [(List.mergeSort_perm distances _).length_eq, hdist_len]
  refine ⟨hranks_perm, hrank_len, ?_, ?_⟩
  · unfold Kagey53.encode
    simp only [Bind.bind, Option.bind]
    have hrew : Kagey53.asWord n (List.map (fun x => List.countP (fun entry => decide (entry.1 < x.1)) distances) distances) =
        some ⟨ranks, hranks_perm⟩ := hasWord
    rw [hrew]
    split_ifs with h
    · rfl
    · exact (h hrank_len).elim
  · have hcan_perm : δ.Perm canonicalBlocks := List.mergeSort_perm canonicalBlocks _
    have hcan_lead : canonicalBlocks.map Kagey53.leader = blocks.map Kagey53.leader := by
      simp [canonicalBlocks, List.map_map, Function.comp_def, leader_shiftLeft]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hcan_perm.length_eq]; simp [canonicalBlocks, hblen]
    · intro b hb
      have hb' := hcan_perm.subset hb
      rw [List.mem_map] at hb'
      rcases hb' with ⟨b0, hb0, rfl⟩
      rw [shiftLeft_length]; exact hbmem b0 hb0
    · exact ((List.Perm.flatten hcan_perm).trans (perm_flatten_map_shiftLeft blocks _)).trans (hflat ▸ π.property)
    · intro b hb
      have hb' := hcan_perm.subset hb
      rw [List.mem_map] at hb'
      rcases hb' with ⟨b0, hb0, rfl⟩
      rw [leader_shiftLeft]
      exact shiftLeft_idxOf_head (leader_mem (hne b0 hb0))
    · exact mergeSort_strict_of_nodup Kagey53.leader canonicalBlocks (hcan_lead ▸ hnd_lead)

private lemma encode_ok {k n : Nat} (hk : 0 < k) (π : Kagey53.Word (k * n)) :
    ∃ δ σ, Kagey53.encode hk π = some (δ, σ) ∧ CanonicalBlocks k n δ := by
  obtain ⟨_, _, henc, hcan⟩ := encode_spec hk π
  exact ⟨_, _, henc, hcan⟩

private lemma mod_shift_cancel {k D s : Nat} (hs : s < k) (hD : k ≤ D) :
    ((D - s) % k + k - D % k) % k = (k - s) % k := by
  have hk : 0 < k := by omega
  have h1 := Nat.div_add_mod D k
  have h2 := Nat.mod_lt D hk
  by_cases hsr : s ≤ D % k
  · have hsub : D - s = k * (D / k) + (D % k - s) := by omega
    have hmod : (D - s) % k = D % k - s := by
      rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have : D % k - s + k - D % k = k - s := by omega
    rw [this]
  · have hq : 1 ≤ D / k := by nlinarith
    have hsub : D - s = k * (D / k - 1) + (k + D % k - s) := by
      have : k * (D / k) = k * (D / k - 1) + k := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hq]
      omega
    have hmod : (D - s) % k = k + D % k - s := by
      rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have : k + D % k - s + k - D % k = (k - s) + k := by omega
    rw [this, Nat.add_mod_right]

private lemma mod_color_recover {k D c : Nat} (hc : c < k) (hD : k ≤ D) :
    (D - (k - (c + k - D % k) % k) % k) % k = c := by
  have hk : 0 < k := by omega
  set sh := (c + k - D % k) % k
  have hsh : sh < k := Nat.mod_lt _ hk
  have h1 := Nat.div_add_mod D k
  have h2 := Nat.mod_lt D hk
  set s := (k - sh) % k
  have hsh_eq : sh = (c + k - D % k) % k := rfl
  have hsum : (D % k + sh) % k = c := by
    by_cases hcd : D % k ≤ c
    · have hshv : sh = c - D % k := by
        rw [hsh_eq, show c + k - D % k = (c - D % k) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hshv, show D % k + (c - D % k) = c by omega, Nat.mod_eq_of_lt hc]
    · have hshv : sh = c + k - D % k := by
        rw [hsh_eq, Nat.mod_eq_of_lt (by omega)]
      rw [hshv, show D % k + (c + k - D % k) = c + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hc]
  by_cases hsh0 : sh = 0
  · have hs0 : s = 0 := by simp [s, hsh0]
    rw [hs0, Nat.sub_zero]
    simpa [hsh0, Nat.mod_eq_of_lt h2] using hsum
  · have hs_val : s = k - sh := by
      simp only [s]; exact Nat.mod_eq_of_lt (by omega)
    rw [hs_val]
    have hq : 1 ≤ D / k := by nlinarith
    have hsub : D - (k - sh) = k * (D / k - 1) + (D % k + sh) := by
      have : k * (D / k) = k * (D / k - 1) + k := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hq]
      omega
    rw [hsub, Nat.mul_add_mod, hsum]

private lemma mapM_decode_eq {n : Nat} {δ : List (List Nat)} (hδ : δ.length = n)
    (l : List Nat) (hl : ∀ x ∈ l, x < n) :
    (l.mapM (fun rank =>
      if h : rank < n then
        do let block ← δ[rank]? ; some ((⟨rank, h⟩ : Fin n), block)
      else none) : Option (List (Fin n × List Nat))) =
    some (l.attach.map fun ⟨r, hr⟩ => ((⟨r, hl r hr⟩ : Fin n), δ.getD r [])) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha : a < n := hl a List.mem_cons_self
    have ht : ∀ x ∈ t, x < n := fun x hx => hl x (List.mem_cons_of_mem a hx)
    rw [List.mapM_cons, ih ht]
    have ha' : a < δ.length := hδ.symm ▸ ha
    simp only [ha, ↓reduceDIte, List.getElem?_eq_getElem ha', Bind.bind, Option.bind,
      Pure.pure, List.attach_cons, List.map_cons, List.map_map, List.getD_eq_getElem?_getD,
      Option.getD_some]
    rfl

private lemma restoreBlocks_perm {k n : Nat} (colors : Fin n → Fin k) (p : Nat)
    (ordered : List (Fin n × List Nat)) :
    (Kagey53.restoreBlocks colors p ordered).Perm (ordered.map Prod.snd).flatten := by
  induction ordered generalizing p with
  | nil => simp [Kagey53.restoreBlocks]
  | cons hd tl ih =>
    rcases hd with ⟨rank, block⟩
    simp only [Kagey53.restoreBlocks, List.map_cons, List.flatten_cons]
    exact (shiftLeft_perm _ block).append (ih _)

private lemma decode_ok {k n : Nat} {δ : List (List Nat)} (hδ : CanonicalBlocks k n δ)
    (σ : Kagey53.Colored k n) :
    ∃ π', Kagey53.decode δ σ = some π' := by
  unfold Kagey53.decode
  have hl : ∀ x ∈ σ.2.val, x < n := fun x hx =>
    List.mem_range.mp (σ.2.property.subset hx)
  have hδlen : δ.length = n := hδ.len
  have hmapM := mapM_decode_eq hδlen σ.2.val hl
  let ordered : List (Fin n × List Nat) :=
    σ.2.val.attach.map fun ⟨r, hr⟩ => ((⟨r, hl r hr⟩ : Fin n), δ.getD r [])
  have hord_snd : ordered.map Prod.snd = σ.2.val.map (fun r => δ.getD r []) := by
    apply List.ext_getElem <;> simp [ordered]
  have hord_perm : (ordered.map Prod.snd).Perm δ := by
    rw [hord_snd]
    have h2 : (List.range n).map (fun r => δ.getD r []) = δ := by
      apply List.ext_getElem
      · simp [hδlen]
      · intro i hi1 hi2
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
    exact (σ.2.property.map (fun r => δ.getD r [])).trans (List.Perm.of_eq h2)
  have hflat_perm : (Kagey53.restoreBlocks σ.1 0 ordered).Perm (List.range (k * n)) :=
    ((restoreBlocks_perm σ.1 0 ordered).trans (List.Perm.flatten hord_perm)).trans hδ.flat_perm
  refine ⟨⟨Kagey53.restoreBlocks σ.1 0 ordered, hflat_perm⟩, ?_⟩
  rw [hmapM]
  simp only [Bind.bind, Option.bind, Kagey53.asWord]
  exact dite_eq_left hflat_perm

private lemma restoreBlocks_inv_encode {k n : Nat} (hk : 0 < k) (colors : Fin n → Fin k)
    (p : Nat) (bs : List (List Nat)) (rs : List (Fin n))
    (hlen : bs.length = rs.length)
    (hb : ∀ b ∈ bs, b.length = k)
    (hcol : ∀ (i : Nat) (hi : i < bs.length),
      (colors (rs[i]'(hlen ▸ hi))).val =
        ((Kagey53.leaderDistances k p bs)[i]'(by rw [leaderDistances_length]; exact hi)).2 % k) :
    Kagey53.restoreBlocks colors p
      (rs.zip (bs.map fun b => Kagey53.shiftLeft (b.idxOf (Kagey53.leader b)) b)) =
    bs.flatten := by
  induction bs generalizing p rs with
  | nil =>
    cases rs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons b rest ih =>
    cases rs with
    | nil => simp at hlen
    | cons r rrest =>
      simp only [List.map_cons, List.zip_cons_cons, Kagey53.restoreBlocks, List.flatten_cons]
      have hblen : b.length = k := hb b List.mem_cons_self
      have hne : b ≠ [] := by intro h0; simp [h0] at hblen; omega
      have hs : b.idxOf (Kagey53.leader b) < k := by
        rw [← hblen]; exact List.idxOf_lt_length_iff.mpr (leader_mem hne)
      rw [leader_shiftLeft]
      have hih := ih (max p (Kagey53.leader b)) rrest (by simpa using hlen)
        (fun x hx => hb x (List.mem_cons_of_mem b hx))
        (fun i hi => by
          have h := hcol (i + 1) (by simpa using hi)
          simpa [Kagey53.leaderDistances] using h)
      rw [hih]
      have hc0 := hcol 0 (by simp)
      simp only [List.getElem_cons_zero, Kagey53.leaderDistances] at hc0
      rw [hc0]
      have hD : k ≤ Kagey53.distanceFromBlockStart k (max p (Kagey53.leader b)) rest.flatten := by
        unfold Kagey53.distanceFromBlockStart; omega
      rw [mod_shift_cancel hs hD]
      have hcan := shiftLeft_cancel (b := b) (s := b.idxOf (Kagey53.leader b)) (hblen.symm ▸ hs)
      rw [hblen] at hcan
      rw [hcan]

private lemma decode_encode {k n : Nat} (hk : 0 < k) (π : Kagey53.Word (k * n))
    {δ : List (List Nat)} {σ : Kagey53.Colored k n}
    (henc : Kagey53.encode hk π = some (δ, σ)) :
    Kagey53.decode δ σ = some π := by
  obtain ⟨hranks, hrl, henc_eq, hδ⟩ := encode_spec hk π
  have hpair := Option.some.inj (henc_eq.symm.trans henc)
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  set blocks := Kagey53.blocksOf k n π.val
  have hlen_pi : π.val.length = k * n := by
    simpa [List.length_range] using π.property.length_eq
  have hblen : blocks.length = n := blocksOf_length k n π.val
  have hflat : blocks.flatten = π.val := blocksOf_flatten hlen_pi
  have hbmem : ∀ b ∈ blocks, b.length = k := fun b hb => blocksOf_mem_length hlen_pi hb
  have hne : ∀ b ∈ blocks, b ≠ [] := fun b hb => by
    intro h0; have := hbmem b hb; simp [h0] at this; omega
  have hnd_pi : π.val.Nodup := π.property.nodup_iff.mpr List.nodup_range
  have hnd_lead : (blocks.map Kagey53.leader).Nodup :=
    nodup_map_leader_of_nodup_flatten (hflat ▸ hnd_pi) hne
  set canonicalBlocks := blocks.map fun block =>
    Kagey53.shiftLeft (block.idxOf (Kagey53.leader block)) block
  set δ0 := canonicalBlocks.mergeSort (fun l r => decide (Kagey53.leader l ≤ Kagey53.leader r))
  set distances := Kagey53.leaderDistances k 0 blocks
  set rankedDistances := distances.mergeSort (fun l r => decide (l.1 ≤ r.1))
  set ranks := distances.map fun (head, _) =>
    distances.countP (fun (entry : Nat × Nat) => decide (entry.1 < head))
  have hdist_fst : distances.map Prod.fst = blocks.map Kagey53.leader :=
    leaderDistances_map_fst k 0 blocks
  have hdist_len : distances.length = n := by rw [leaderDistances_length, hblen]
  have hcan_lead : canonicalBlocks.map Kagey53.leader = blocks.map Kagey53.leader := by
    simp [canonicalBlocks, List.map_map, Function.comp_def, leader_shiftLeft]
  unfold Kagey53.decode
  have hl : ∀ x ∈ ranks, x < n := fun x hx => List.mem_range.mp (hranks.subset hx)
  rw [mapM_decode_eq hδ.len ranks hl]
  simp only [Bind.bind, Option.bind]
  set rs : List (Fin n) := ranks.attach.map fun ⟨r, hr⟩ => (⟨r, hl r hr⟩ : Fin n)
  have hrs_len : blocks.length = rs.length := by
    rw [hblen]; simp [rs, ranks, hdist_len]
  have hord_eq : (ranks.attach.map fun ⟨r, hr⟩ => ((⟨r, hl r hr⟩ : Fin n), δ0.getD r [])) =
      rs.zip canonicalBlocks := by
    apply List.ext_getElem
    · simp [rs, canonicalBlocks, ranks, hdist_len, hblen]
    · intro i hi1 hi2
      have hi_n : i < n := by simpa [ranks, hdist_len] using hi1
      simp only [List.getElem_map, List.getElem_attach, List.getElem_zip, rs, Prod.mk.injEq, true_and]
      have hi_can : i < canonicalBlocks.length := by
        rw [show canonicalBlocks.length = blocks.length from List.length_map _, hblen]; exact hi_n
      have hi_r : i < ranks.length := by
        rw [show ranks.length = distances.length from List.length_map _, hdist_len]; exact hi_n
      have hri : ranks[i]'hi_r =
          canonicalBlocks.countP (fun y => decide (Kagey53.leader y < Kagey53.leader (canonicalBlocks[i]'hi_can))) := by
        simp only [ranks, List.getElem_map]
        have hf : (distances[i]'(by rw [hdist_len]; exact hi_n)).1 =
            Kagey53.leader (canonicalBlocks[i]'hi_can) := by
          have h1 : (distances.map Prod.fst)[i]'(by rw [List.length_map, hdist_len]; exact hi_n) =
              (canonicalBlocks.map Kagey53.leader)[i]'(by rw [List.length_map]; exact hi_can) := by
            simp [hdist_fst, hcan_lead]
          simpa using h1
        rw [hf]
        have hc1 : distances.countP (fun entry => decide (entry.1 < Kagey53.leader (canonicalBlocks[i]'hi_can))) =
            (distances.map Prod.fst).countP (fun z => decide (z < Kagey53.leader (canonicalBlocks[i]'hi_can))) := by
          rw [List.countP_map]; simp [Function.comp_def]
        have hc2 : canonicalBlocks.countP (fun y => decide (Kagey53.leader y < Kagey53.leader (canonicalBlocks[i]'hi_can))) =
            (canonicalBlocks.map Kagey53.leader).countP (fun z => decide (z < Kagey53.leader (canonicalBlocks[i]'hi_can))) :=
          (List.countP_map (f := Kagey53.leader) (l := canonicalBlocks)
            (p := fun z => decide (z < Kagey53.leader (canonicalBlocks[i]'hi_can)))).symm
        rw [hc1, hc2, hdist_fst, hcan_lead]
      obtain ⟨hr, hget⟩ := mergeSort_getElem_rank Kagey53.leader canonicalBlocks (hcan_lead ▸ hnd_lead)
        (List.getElem_mem hi_can)
      have hr_lt : ranks[i]'hi_r < δ0.length := hδ.len.symm ▸ hl _ (List.getElem_mem hi_r)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some]
      simpa [δ0, ← hri] using hget
  rw [hord_eq]
  have hcol : ∀ (i : Nat) (hi : i < blocks.length),
      (rankedDistances[(rs[i]'(hrs_len ▸ hi)).val]'(hrl.symm ▸ (rs[i]'(hrs_len ▸ hi)).isLt)).2 % k =
        ((Kagey53.leaderDistances k 0 blocks)[i]'(by rw [leaderDistances_length]; exact hi)).2 % k := by
    intro i hi
    have hi_n : i < n := hblen ▸ hi
    obtain ⟨hr, hget⟩ := mergeSort_getElem_rank Prod.fst distances (hdist_fst ▸ hnd_lead)
      (List.getElem_mem (show i < distances.length by rw [hdist_len]; exact hi_n))
    have hri : (rs[i]'(hrs_len ▸ hi)).val =
        distances.countP (fun y => decide (y.1 < (distances[i]'(by rw [hdist_len]; exact hi_n)).1)) := by
      simp [rs, ranks]
    have hget' : rankedDistances[(rs[i]'(hrs_len ▸ hi)).val]'(hrl.symm ▸ (rs[i]'(hrs_len ▸ hi)).isLt) =
        distances[i]'(by rw [hdist_len]; exact hi_n) := by
      simpa [rankedDistances, ← hri] using hget
    rw [hget']
  rw [restoreBlocks_inv_encode hk _ 0 blocks rs hrs_len hbmem hcol, hflat]
  simp only [Kagey53.asWord, π.property, ↓reduceDIte]
  rfl

private lemma blocksOf_restoreBlocks {k n : Nat} (hk : 0 < k) (colors : Fin n → Fin k)
    (p : Nat) (ordered : List (Fin n × List Nat))
    (hlen : ∀ x ∈ ordered, x.2.length = k) :
    let w := Kagey53.restoreBlocks colors p ordered
    let bs := Kagey53.blocksOf k ordered.length w
    bs.flatten = w ∧
    (∀ b ∈ bs, b.length = k) ∧
    bs.map Kagey53.leader = ordered.map (fun x => Kagey53.leader x.2) ∧
    ((∀ x ∈ ordered, x.2.Nodup ∧ x.2.head? = some (Kagey53.leader x.2)) →
      bs.map (fun b => Kagey53.shiftLeft (b.idxOf (Kagey53.leader b)) b) =
        ordered.map Prod.snd) ∧
    ((∀ x ∈ ordered, x.2.Nodup ∧ x.2.head? = some (Kagey53.leader x.2)) →
      (Kagey53.leaderDistances k p bs).map (fun d => d.2 % k) =
        ordered.map (fun x => (colors x.1).val)) := by
  induction ordered generalizing p with
  | nil =>
    simp [Kagey53.restoreBlocks, Kagey53.blocksOf, Kagey53.leaderDistances]
  | cons hd tl ih =>
    rcases hd with ⟨rank, block⟩
    have hblen : block.length = k := hlen (rank, block) List.mem_cons_self
    have htl : ∀ x ∈ tl, x.2.length = k := fun x hx => hlen x (List.mem_cons_of_mem _ hx)
    set nextMax := max p (Kagey53.leader block)
    set suffix := Kagey53.restoreBlocks colors nextMax tl
    set D := Kagey53.distanceFromBlockStart k nextMax suffix
    set sh := ((colors rank).val + k - D % k) % k
    set b' := Kagey53.shiftLeft sh block
    have hb'_len : b'.length = k := by rw [shiftLeft_length, hblen]
    have hrec := ih nextMax htl
    dsimp only at hrec
    have hbs : Kagey53.blocksOf k (tl.length + 1) (b' ++ suffix) =
        b' :: Kagey53.blocksOf k tl.length suffix := blocksOf_append hb'_len
    simp only [Kagey53.restoreBlocks, List.length_cons]
    change let w := b' ++ suffix
      let bs := Kagey53.blocksOf k (tl.length + 1) w
      _
    dsimp only
    rw [hbs]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [List.flatten_cons, hrec.1]
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hb'_len
      · exact hrec.2.1 b hb
    · rw [List.map_cons, List.map_cons, leader_shiftLeft, hrec.2.2.1]
    · intro hgood
      have hgood_hd := hgood (rank, block) List.mem_cons_self
      have hgood_tl : ∀ x ∈ tl, x.2.Nodup ∧ x.2.head? = some (Kagey53.leader x.2) :=
        fun x hx => hgood x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons]
      congr 1
      · have hsh_lt : sh < block.length := by rw [hblen]; exact Nat.mod_lt _ hk
        rw [leader_shiftLeft, idxOf_shiftLeft_of_head hgood_hd.1 hgood_hd.2 hsh_lt]
        exact shiftLeft_cancel hsh_lt
      · exact hrec.2.2.2.1 hgood_tl
    · intro hgood
      have hgood_hd := hgood (rank, block) List.mem_cons_self
      have hgood_tl : ∀ x ∈ tl, x.2.Nodup ∧ x.2.head? = some (Kagey53.leader x.2) :=
        fun x hx => hgood x (List.mem_cons_of_mem _ hx)
      simp only [Kagey53.leaderDistances, List.map_cons]
      congr 1
      · rw [leader_shiftLeft, hrec.1]
        have hsh_lt : sh < block.length := by rw [hblen]; exact Nat.mod_lt _ hk
        rw [idxOf_shiftLeft_of_head hgood_hd.1 hgood_hd.2 hsh_lt, hblen]
        exact mod_color_recover (colors rank).isLt (by unfold Kagey53.distanceFromBlockStart; omega)
      · rw [leader_shiftLeft]
        exact hrec.2.2.2.2 hgood_tl

private lemma encode_decode {k n : Nat} (hk : 0 < k) {δ : List (List Nat)}
    (hδ : CanonicalBlocks k n δ) (σ : Kagey53.Colored k n) {π' : Kagey53.Word (k * n)}
    (hdec : Kagey53.decode δ σ = some π') :
    Kagey53.encode hk π' = some (δ, σ) := by
  have hl : ∀ x ∈ σ.2.val, x < n := fun x hx =>
    List.mem_range.mp (σ.2.property.subset hx)
  set ordered : List (Fin n × List Nat) :=
    σ.2.val.attach.map fun ⟨r, hr⟩ => ((⟨r, hl r hr⟩ : Fin n), δ.getD r [])
  have hpi'_val : π'.val = Kagey53.restoreBlocks σ.1 0 ordered := by
    unfold Kagey53.decode at hdec
    have hmapM := mapM_decode_eq hδ.len σ.2.val hl
    rw [hmapM] at hdec
    simp only [Bind.bind, Option.bind] at hdec
    unfold Kagey53.asWord at hdec
    split_ifs at hdec with hperm
    exact (congrArg Subtype.val (Option.some.inj hdec)).symm
  have hord_len : ordered.length = n := by
    simpa [ordered, List.length_range] using σ.2.property.length_eq
  have hord_blen : ∀ x ∈ ordered, x.2.length = k := by
    intro x hx
    simp only [ordered, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hx
    rcases hx with ⟨r, hr, rfl⟩
    have hr_lt : r < δ.length := hδ.len.symm ▸ hl r hr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some]
    exact hδ.block_len _ (List.getElem_mem hr_lt)
  have hord_good : ∀ x ∈ ordered, x.2.Nodup ∧ x.2.head? = some (Kagey53.leader x.2) := by
    intro x hx
    simp only [ordered, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hx
    rcases hx with ⟨r, hr, rfl⟩
    have hr_lt : r < δ.length := hδ.len.symm ▸ hl r hr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some]
    exact ⟨hδ.nodup_mem (List.getElem_mem hr_lt), hδ.head_leader _ (List.getElem_mem hr_lt)⟩
  have hbr := blocksOf_restoreBlocks hk σ.1 0 ordered hord_blen
  dsimp only at hbr
  have hord_snd_perm : (ordered.map Prod.snd).Perm δ := by
    have h1 : ordered.map Prod.snd = σ.2.val.map (fun r => δ.getD r []) := by
      apply List.ext_getElem <;> simp [ordered]
    have h2 : (List.range n).map (fun r => δ.getD r []) = δ := by
      apply List.ext_getElem
      · simp [hδ.len]
      · intro i hi1 hi2
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
    rw [h1]
    exact (σ.2.property.map (fun r => δ.getD r [])).trans (List.Perm.of_eq h2)
  obtain ⟨hranks', hrl', henc', hδ'⟩ := encode_spec hk π'
  set bs := Kagey53.blocksOf k n π'.val
  have hbs_eq : bs = Kagey53.blocksOf k ordered.length (Kagey53.restoreBlocks σ.1 0 ordered) := by
    simp [bs, hord_len, hpi'_val]
  set canonicalBlocks := bs.map fun b => Kagey53.shiftLeft (b.idxOf (Kagey53.leader b)) b
  set δ' := canonicalBlocks.mergeSort (fun l r => decide (Kagey53.leader l ≤ Kagey53.leader r))
  set distances := Kagey53.leaderDistances k 0 bs
  set rankedDistances := distances.mergeSort (fun l r => decide (l.1 ≤ r.1))
  set ranks := distances.map fun (head, _) =>
    distances.countP (fun (entry : Nat × Nat) => decide (entry.1 < head))
  have hcan_eq : canonicalBlocks = ordered.map Prod.snd := by
    simp only [canonicalBlocks, hbs_eq]; exact hbr.2.2.2.1 hord_good
  have hδ'_eq : δ' = δ := by
    have hperm : δ'.Perm δ := (List.mergeSort_perm _ _).trans (hcan_eq ▸ hord_snd_perm)
    exact eq_of_perm_strict_map Kagey53.leader hperm hδ'.strict_leaders hδ.strict_leaders
  have hdist_fst : distances.map Prod.fst = ordered.map (fun x => Kagey53.leader x.2) := by
    rw [leaderDistances_map_fst, hbs_eq, hbr.2.2.1]
  have hdist_perm_lead : (distances.map Prod.fst).Perm (δ.map Kagey53.leader) := by
    rw [hdist_fst]
    have : ordered.map (fun x => Kagey53.leader x.2) = (ordered.map Prod.snd).map Kagey53.leader := by
      simp [List.map_map, Function.comp_def]
    rw [this]
    exact hord_snd_perm.map _
  have hranks_eq : ranks = σ.2.val := by
    apply List.ext_getElem
    · simp [ranks, distances, leaderDistances_length, bs, blocksOf_length, List.length_range, σ.2.property.length_eq]
    · intro i hi1 hi2
      have hi_n : i < n := by simpa [List.length_range, σ.2.property.length_eq] using hi2
      simp only [ranks, List.getElem_map]
      have hf : (distances[i]'(by simpa [ranks] using hi1)).1 =
          (δ.map Kagey53.leader)[σ.2.val[i]'hi2]'(by simp [hδ.len, hl _ (List.getElem_mem hi2)]) := by
        have h1 : (distances.map Prod.fst)[i]'(by simpa [ranks] using hi1) =
            (ordered.map (fun x => Kagey53.leader x.2))[i]'(by simp [hord_len, hi_n]) := by
          simp [hdist_fst]
        have hr_lt : σ.2.val[i]'hi2 < δ.length := hδ.len.symm ▸ hl _ (List.getElem_mem hi2)
        simpa [ordered, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt] using h1
      rw [hf]
      have hc : distances.countP (fun entry => decide (entry.1 < (δ.map Kagey53.leader)[σ.2.val[i]'hi2]'(by simp [hδ.len, hl _ (List.getElem_mem hi2)]))) =
          (δ.map Kagey53.leader).countP (fun z => decide (z < (δ.map Kagey53.leader)[σ.2.val[i]'hi2]'(by simp [hδ.len, hl _ (List.getElem_mem hi2)]))) := by
        rw [← hdist_perm_lead.countP_eq, List.countP_map]; simp [Function.comp_def]
      rw [hc]
      exact countP_lt_of_strict hδ.strict_leaders (σ.2.val[i]'hi2) (by simp [hδ.len, hl _ (List.getElem_mem hi2)])
  have hnd_lead : (distances.map Prod.fst).Nodup :=
    hdist_perm_lead.nodup_iff.mpr (hδ.strict_leaders.imp fun h => ne_of_lt h)
  have hdist_mod : distances.map (fun d => d.2 % k) = ordered.map (fun x => (σ.1 x.1).val) := by
    rw [show distances = Kagey53.leaderDistances k 0 (Kagey53.blocksOf k ordered.length (Kagey53.restoreBlocks σ.1 0 ordered)) by
      simp [distances, hbs_eq]]
    exact hbr.2.2.2.2 hord_good
  have hdist_len : distances.length = n := by
    rw [leaderDistances_length]; exact blocksOf_length k n π'.val
  rw [henc']
  congr 1
  rcases σ with ⟨c, τ⟩
  refine Prod.ext hδ'_eq (Prod.ext ?_ (Subtype.ext hranks_eq))
  funext r
  apply Fin.ext
  have hr_mem : r.val ∈ τ.val := τ.property.symm.subset (List.mem_range.mpr r.isLt)
  obtain ⟨i, hi, hir⟩ := List.mem_iff_getElem.mp hr_mem
  have hi_n : i < n := by simpa [List.length_range, τ.property.length_eq] using hi
  have hri_rank : distances.countP (fun y => decide (y.1 < (distances[i]'(by rw [hdist_len]; exact hi_n)).1)) = r.val := by
    have hget : ranks[i]'(by simp [ranks, hdist_len, hi_n]) = τ.val[i]'hi := by
      simp [hranks_eq]
    simpa [ranks, hir] using hget
  obtain ⟨hr', hget'⟩ := mergeSort_getElem_rank Prod.fst distances hnd_lead
    (List.getElem_mem (show i < distances.length by rw [hdist_len]; exact hi_n))
  have hget'' : rankedDistances[r.val]'(hrl'.symm ▸ r.isLt) = distances[i]'(by rw [hdist_len]; exact hi_n) := by
    simpa [rankedDistances, ← hri_rank] using hget'
  dsimp only
  change (rankedDistances[r.val]'(hrl'.symm ▸ r.isLt)).2 % k = (c r).val
  rw [hget'']
  have hm' : (distances.map (fun d => d.2 % k))[i]'(by simp [hdist_len, hi_n]) =
      (ordered.map (fun x => (c x.1).val))[i]'(by simp [hord_len, hi_n]) := by
    simp [hdist_mod]
  simp only [List.getElem_map, ordered, List.getElem_attach] at hm'
  rw [hm']
  exact congrArg (fun x : Fin n => (c x).val) (Fin.ext (by simpa using hir))

-- Part 2: Characterization of Kagey53.cycles and kCycles = coloredFixedPoints

private lemma scan_eq_append (record : Nat) (curRev : List Nat) (compRev : List (List Nat)) (rem : List Nat) :
    Kagey53.cycles.scan record curRev compRev rem =
    compRev.reverse ++ Kagey53.cycles.scan record curRev [] rem := by
  induction rem generalizing record curRev compRev with
  | nil => simp [Kagey53.cycles.scan]
  | cons a rest ih =>
    simp only [Kagey53.cycles.scan]
    split_ifs with h
    · rw [ih a [a] (curRev.reverse :: compRev), ih a [a] [curRev.reverse]]
      simp [List.append_assoc]
    · exact ih record (a :: curRev) compRev

private lemma scan_eq_cons_findIdx (record : Nat) (curRev rem : List Nat) :
    let t := rem.findIdx (fun x => decide (record < x))
    (∀ h : t < rem.length,
      Kagey53.cycles.scan record curRev [] rem =
        (curRev.reverse ++ rem.take t) ::
          Kagey53.cycles.scan (rem[t]'h) [rem[t]'h] [] (rem.drop (t + 1))) ∧
    (¬ t < rem.length →
      Kagey53.cycles.scan record curRev [] rem = [curRev.reverse ++ rem]) := by
  induction rem generalizing curRev with
  | nil =>
    simp [Kagey53.cycles.scan]
  | cons a rest ih =>
    simp only [Kagey53.cycles.scan, List.findIdx_cons]
    by_cases h : record < a
    · simp only [h, decide_true, ↓reduceIte]
      refine ⟨fun _ => ?_, fun hnt => by simp at hnt⟩
      rw [scan_eq_append]; simp
    · simp only [h, decide_false, ↓reduceIte]
      have hrec := ih (a :: curRev)
      dsimp only at hrec
      refine ⟨fun ht => ?_, fun hnt => ?_⟩
      · have ht' : rest.findIdx (fun x => decide (record < x)) < rest.length := by simpa using ht
        rw [hrec.1 ht']
        simp [List.reverse_cons, List.append_assoc]
      · have hnt' : ¬ rest.findIdx (fun x => decide (record < x)) < rest.length := by simpa using hnt
        rw [hrec.2 hnt']
        simp [List.reverse_cons, List.append_assoc]

private lemma drop_range_eq_cons {m p : Nat} (hp : p < m) :
    (List.range m).drop p = p :: (List.range m).drop (p + 1) := by
  rw [← List.cons_getElem_drop_succ (h := by simp [hp])]
  simp

private lemma countP_drop_range_zero {m a b : Nat} (f : Nat → Bool)
    (hab : a ≤ b) (hbm : b ≤ m) (hzero : ∀ i, a ≤ i → i < b → f i = false) :
    ((List.range m).drop a).countP f = ((List.range m).drop b).countP f := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; rfl
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; rfl
    · have hab' : a ≤ b := by omega
      rw [ih hab' (by omega) (fun i h1 h2 => hzero i h1 (by omega))]
      rw [drop_range_eq_cons (by omega : b < m), List.countP_cons, hzero b hab' (by omega)]
      simp

private lemma scan_countP_eq_range (w : List Nat) (_hnd : w.Nodup) (q : Nat → Nat → Bool) :
    ∀ (k : Nat) (p : Nat) (hp : p < w.length), w.length - p ≤ k →
      (∀ j (hj : j < p), w[j]'(hj.trans hp) < w[p]'hp) →
      (Kagey53.cycles.scan (w[p]'hp) [w[p]'hp] [] (w.drop (p + 1))).countP
        (fun c => match c with | [] => false | a :: _ => q a c.length) =
      ((List.range w.length).drop p).countP (fun i =>
        if hi : i < w.length then
          decide (∀ j (hj : j < i), w[j]'(hj.trans hi) < w[i]'hi) &&
          q (w[i]'hi) ((w.drop (i + 1)).findIdx (fun x => decide (w[i]'hi < x)) + 1)
        else false) := by
  intro k
  induction k with
  | zero =>
    intro p hp hle; omega
  | succ k ih =>
    intro p hp hle hrec
    set rem := w.drop (p + 1)
    set t := rem.findIdx (fun x => decide (w[p]'hp < x))
    have hscan := scan_eq_cons_findIdx (w[p]'hp) [w[p]'hp] rem
    dsimp only at hscan
    rw [drop_range_eq_cons hp, List.countP_cons]
    simp only [hp, ↓reduceDIte]
    by_cases ht : t < rem.length
    · rw [hscan.1 ht, List.countP_cons]
      have hhead : ([w[p]'hp].reverse ++ rem.take t) = w[p]'hp :: rem.take t := by simp
      have hlen_c : (w[p]'hp :: rem.take t).length = t + 1 := by
        simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt ht)]
      rw [hhead, hlen_c]
      have hp' : p + 1 + t < w.length := by
        have : rem.length = w.length - (p + 1) := by simp [rem]
        omega
      have hrem_get : rem[t]'ht = w[p + 1 + t]'hp' := by simp [rem]
      have hdrop_eq : rem.drop (t + 1) = w.drop (p + 1 + t + 1) := by
        simp only [rem, List.drop_drop, Nat.add_assoc]
      have hgt : w[p]'hp < w[p + 1 + t]'hp' := by
        have h1 := List.findIdx_getElem (w := ht)
        rw [← hrem_get]
        exact of_decide_eq_true h1
      have hrec' : ∀ j (hj : j < p + 1 + t), w[j]'(hj.trans hp') < w[p + 1 + t]'hp' := by
        intro j hj
        by_cases hjp : j < p
        · exact (hrec j hjp).trans hgt
        · by_cases hjeq : j = p
          · subst hjeq; exact hgt
          · have hj' : j - (p + 1) < t := by omega
            have hnot := List.not_of_lt_findIdx hj'
            have hremj : rem[j - (p + 1)]'(by omega) = w[j]'(hj.trans hp') := by
              simp only [rem, List.getElem_drop]; congr 1; omega
            have hnot' : ¬ w[p]'hp < w[j]'(hj.trans hp') := by simpa [hremj] using hnot
            omega
      have hzero : ∀ i, p + 1 ≤ i → i < p + 1 + t →
          (if hi : i < w.length then
            decide (∀ j (hj : j < i), w[j]'(hj.trans hi) < w[i]'hi) &&
            q (w[i]'hi) ((w.drop (i + 1)).findIdx (fun x => decide (w[i]'hi < x)) + 1)
          else false) = false := by
        intro i hi1 hi2
        have hi : i < w.length := by omega
        simp only [hi, ↓reduceDIte, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_forall, not_lt]
        left
        refine ⟨p, by omega, ?_⟩
        have hi' : i - (p + 1) < t := by omega
        have hnot := List.not_of_lt_findIdx hi'
        have hremi : rem[i - (p + 1)]'(by omega) = w[i]'hi := by
          simp only [rem, List.getElem_drop]; congr 1; omega
        rw [hremi] at hnot
        simpa using hnot
      rw [countP_drop_range_zero _ (by omega : p + 1 ≤ p + 1 + t) (Nat.le_of_lt hp') hzero]
      rw [hrem_get, hdrop_eq, ih (p + 1 + t) hp' (by omega) hrec']
      dsimp only
      by_cases hq : q (w[p]'hp) (t + 1) = true <;> simp [hq, t, rem]; omega
    · rw [hscan.2 ht, List.countP_singleton]
      have ht_eq : t = rem.length := Nat.le_antisymm List.findIdx_le_length (Nat.le_of_not_lt ht)
      have hhead : ([w[p]'hp].reverse ++ rem) = w[p]'hp :: rem := by simp
      rw [hhead]
      have hlen_c : (w[p]'hp :: rem).length = t + 1 := by simp [ht_eq]
      rw [hlen_c]
      have hzero : ∀ i, p + 1 ≤ i → i < w.length →
          (if hi : i < w.length then
            decide (∀ j (hj : j < i), w[j]'(hj.trans hi) < w[i]'hi) &&
            q (w[i]'hi) ((w.drop (i + 1)).findIdx (fun x => decide (w[i]'hi < x)) + 1)
          else false) = false := by
        intro i hi1 hi2
        simp only [hi2, ↓reduceDIte, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_forall, not_lt]
        left
        refine ⟨p, by omega, ?_⟩
        have hi' : i - (p + 1) < t := by
          have : rem.length = w.length - (p + 1) := by simp [rem]
          omega
        have hnot := List.not_of_lt_findIdx hi'
        have hremi : rem[i - (p + 1)]'(by omega) = w[i]'hi2 := by
          simp only [rem, List.getElem_drop]; congr 1; omega
        rw [hremi] at hnot
        simpa using hnot
      rw [countP_drop_range_zero _ (by omega : p + 1 ≤ w.length) le_rfl hzero]
      have hnil : (List.range w.length).drop w.length = [] := List.drop_eq_nil_of_le (by simp)
      rw [hnil, List.countP_nil]
      dsimp only
      by_cases hq : q (w[p]'hp) (t + 1) = true
      · simp [hq, t, rem]; exact hrec
      · simp [hq, t, rem]

private lemma cycles_countP_eq_range (w : List Nat) (hnd : w.Nodup) (q : Nat → Nat → Bool) :
    (Kagey53.cycles w).countP
      (fun c => match c with | [] => false | a :: _ => q a c.length) =
    (List.range w.length).countP (fun i =>
      if hi : i < w.length then
        decide (∀ j (hj : j < i), w[j]'(hj.trans hi) < w[i]'hi) &&
        q (w[i]'hi) ((w.drop (i + 1)).findIdx (fun x => decide (w[i]'hi < x)) + 1)
      else false) := by
  cases w with
  | nil => simp [Kagey53.cycles]
  | cons a rest =>
    simp only [Kagey53.cycles]
    have h := scan_countP_eq_range (a :: rest) hnd q (a :: rest).length 0 (by simp) (by simp) (by intro j hj; omega)
    simpa using h

private lemma leaderDistances_getElem (k : Nat) (p : Nat) (bs : List (List Nat))
    (i : Nat) (hi : i < bs.length) :
    (Kagey53.leaderDistances k p bs)[i]'(by rw [leaderDistances_length]; exact hi) =
      (Kagey53.leader (bs[i]'hi),
       Kagey53.distanceFromBlockStart k
         (((bs.take (i + 1)).map Kagey53.leader).foldl max p)
         ((bs.drop (i + 1)).flatten) -
       (bs[i]'hi).idxOf (Kagey53.leader (bs[i]'hi))) := by
  induction bs generalizing p i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero =>
      simp [Kagey53.leaderDistances]
    | succ i =>
      simp only [Kagey53.leaderDistances, List.getElem_cons_succ]
      rw [ih (max p (Kagey53.leader b)) i (by simpa using hi)]
      simp

private lemma flatten_getElem_of_uniform {k : Nat} {bs : List (List Nat)}
    (hb : ∀ b ∈ bs, b.length = k) {i s : Nat} (hi : i < bs.length) (hs : s < k) :
    ∃ h : i * k + s < bs.flatten.length,
      bs.flatten[i * k + s]'h = (bs[i]'hi)[s]'(by rw [hb _ (List.getElem_mem hi)]; exact hs) := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b rest ih =>
    have hblen : b.length = k := hb b List.mem_cons_self
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero]
      refine ⟨by simp [hblen]; omega, ?_⟩
      rw [List.getElem_append_left (by omega)]
    | succ i =>
      have hi' : i < rest.length := by simpa using hi
      obtain ⟨h', hget'⟩ := ih (fun x hx => hb x (List.mem_cons_of_mem b hx)) hi'
      have hpos : (i + 1) * k + s = b.length + (i * k + s) := by
        rw [hblen, Nat.add_mul, Nat.one_mul]; omega
      refine ⟨by simp only [List.flatten_cons, List.length_append]; omega, ?_⟩
      simp only [List.flatten_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by omega)]
      convert hget' using 2
      omega

private lemma flatten_drop_of_uniform {k : Nat} {bs : List (List Nat)}
    (hb : ∀ b ∈ bs, b.length = k) (i : Nat) :
    bs.flatten.drop (i * k) = (bs.drop i).flatten := by
  induction bs generalizing i with
  | nil => simp
  | cons b rest ih =>
    have hblen : b.length = k := hb b List.mem_cons_self
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.flatten_cons, List.drop_succ_cons]
      rw [show (i + 1) * k = b.length + i * k by rw [hblen, Nat.add_mul, Nat.one_mul]; omega]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
      rw [show b.length + i * k - b.length = i * k by omega]
      exact ih (fun x hx => hb x (List.mem_cons_of_mem b hx)) i

private lemma findIdx_append_of_forall_false {α : Type*} (p : α → Bool) (l1 l2 : List α)
    (h : ∀ x ∈ l1, p x = false) :
    (l1 ++ l2).findIdx p = l1.length + l2.findIdx p := by
  induction l1 with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, List.findIdx_cons, h a List.mem_cons_self, Bool.false_eq_true,
      ↓reduceIte, List.length_cons, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]
    omega

private lemma findIdx_le_of_getElem {α : Type*} (p : α → Bool) (l : List α) {i : Nat}
    (hi : i < l.length) (hp : p (l[i]'hi) = true) :
    l.findIdx p ≤ i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hp
      simp [List.findIdx_cons, hp]
    | succ i =>
      simp only [List.getElem_cons_succ] at hp
      simp only [List.findIdx_cons]
      cases h : p a
      · simp [ih (by simpa using hi) hp]
      · simp

private lemma kCycles_eq_coloredFixedPoints {k n : Nat} (hk : 0 < k) (π : Kagey53.Word (k * n))
    {δ : List (List Nat)} {σ : Kagey53.Colored k n}
    (henc : Kagey53.encode hk π = some (δ, σ)) :
    Kagey53.coloredFixedPoints σ = Kagey53.kCycles k π := by
  obtain ⟨hranks, hrl, henc_eq, hδ⟩ := encode_spec hk π
  have hpair := Option.some.inj (henc_eq.symm.trans henc)
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  set blocks := Kagey53.blocksOf k n π.val
  have hlen_pi : π.val.length = k * n := by
    simpa [List.length_range] using π.property.length_eq
  have hblen : blocks.length = n := blocksOf_length k n π.val
  have hflat : blocks.flatten = π.val := blocksOf_flatten hlen_pi
  have hbmem : ∀ b ∈ blocks, b.length = k := fun b hb => blocksOf_mem_length hlen_pi hb
  have hne : ∀ b ∈ blocks, b ≠ [] := fun b hb => by
    intro h0; have := hbmem b hb; simp [h0] at this; omega
  have hnd_pi : π.val.Nodup := π.property.nodup_iff.mpr List.nodup_range
  have hnd_lead : (blocks.map Kagey53.leader).Nodup :=
    nodup_map_leader_of_nodup_flatten (hflat ▸ hnd_pi) hne
  set distances := Kagey53.leaderDistances k 0 blocks
  set rankedDistances := distances.mergeSort (fun l r => decide (l.1 ≤ r.1))
  set ranks := distances.map fun (head, _) =>
    distances.countP (fun (entry : Nat × Nat) => decide (entry.1 < head))
  have hdist_fst : distances.map Prod.fst = blocks.map Kagey53.leader :=
    leaderDistances_map_fst k 0 blocks
  have hdist_len : distances.length = n := by rw [leaderDistances_length, hblen]
  have hranks_len : ranks.length = n := by simp [ranks, hdist_len]
  have hnd_ranks : ranks.Nodup := hranks.nodup_iff.mpr List.nodup_range
  -- Express both counts via cycles_countP_eq_range
  have h_cfp : Kagey53.coloredFixedPoints
      (fun i => ⟨(rankedDistances[i.val]'(hrl.symm ▸ i.isLt)).2 % k, Nat.mod_lt _ hk⟩, ⟨ranks, hranks⟩) =
      (List.range n).countP (fun i =>
        if hi : i < n then
          decide (∀ j (hj : j < i), Kagey53.leader (blocks[j]'(hblen.symm ▸ hj.trans hi)) <
            Kagey53.leader (blocks[i]'(hblen.symm ▸ hi))) &&
          decide (i + 1 = n ∨ ∃ h1 : i + 1 < n,
            Kagey53.leader (blocks[i]'(hblen.symm ▸ hi)) < Kagey53.leader (blocks[i + 1]'(hblen.symm ▸ h1))) &&
          decide ((distances[i]'(hdist_len.symm ▸ hi)).2 % k = 0)
        else false) := by
    unfold Kagey53.coloredFixedPoints
    have hq : (fun cycle : List Nat => match cycle with
        | [letter] => if h : letter < n then
            ((rankedDistances[letter]'(hrl.symm ▸ h)).2 % k == 0) else false
        | _ => false) =
      (fun c : List Nat => match c with
        | [] => false
        | a :: _ => (c.length == 1) && (if h : a < n then
            ((rankedDistances[a]'(hrl.symm ▸ h)).2 % k == 0) else false)) := by
      funext c; cases c with | nil => rfl | cons a t => cases t <;> simp
    change (Kagey53.cycles ranks).countP (fun cycle => match cycle with
        | [letter] => if h : letter < n then
            ((rankedDistances[letter]'(hrl.symm ▸ h)).2 % k == 0) else false
        | _ => false) = _
    rw [hq, cycles_countP_eq_range ranks hnd_ranks
      (fun a len => (len == 1) && (if h : a < n then ((rankedDistances[a]'(hrl.symm ▸ h)).2 % k == 0) else false))]
    have hrange : List.range ranks.length = List.range n := by rw [hranks_len]
    rw [hrange]
    apply List.countP_congr
    intro i hi_mem
    have hi : i < n := List.mem_range.mp hi_mem
    have hi_r : i < ranks.length := hranks_len.symm ▸ hi
    simp only [hi, hi_r, ↓reduceDIte]
    -- Order equivalence between ranks and block leaders
    have hord : ∀ (a b : Nat) (ha : a < n) (hb : b < n),
        ranks[a]'(hranks_len.symm ▸ ha) < ranks[b]'(hranks_len.symm ▸ hb) ↔
        Kagey53.leader (blocks[a]'(hblen.symm ▸ ha)) < Kagey53.leader (blocks[b]'(hblen.symm ▸ hb)) := by
      intro a b ha hb
      have hget : ∀ c (hc : c < n),
          ranks[c]'(hranks_len.symm ▸ hc) =
          (blocks.map Kagey53.leader).countP (fun z => decide (z < Kagey53.leader (blocks[c]'(hblen.symm ▸ hc)))) := by
        intro c hc
        simp only [ranks, List.getElem_map]
        have hf : (distances[c]'(hdist_len.symm ▸ hc)).1 = Kagey53.leader (blocks[c]'(hblen.symm ▸ hc)) := by
          have h1 : (distances.map Prod.fst)[c]'(by rw [List.length_map, hdist_len]; exact hc) =
              (blocks.map Kagey53.leader)[c]'(by rw [List.length_map, hblen]; exact hc) := by simp [hdist_fst]
          simpa using h1
        rw [hf, show distances.countP (fun entry => decide (entry.1 < Kagey53.leader (blocks[c]'(hblen.symm ▸ hc)))) =
            (distances.map Prod.fst).countP (fun z => decide (z < Kagey53.leader (blocks[c]'(hblen.symm ▸ hc)))) by
          rw [List.countP_map]; simp [Function.comp_def], hdist_fst]
      rw [hget a ha, hget b hb]
      set L := blocks.map Kagey53.leader
      set s := L.mergeSort (fun x y => decide (x ≤ y))
      have hperm : s.Perm L := List.mergeSort_perm L _
      have hstrict : s.Pairwise (· < ·) := by
        simpa [s] using mergeSort_strict_of_nodup id L (by simpa using hnd_lead)
      have ha_mem : Kagey53.leader (blocks[a]'(hblen.symm ▸ ha)) ∈ s :=
        hperm.symm.subset (List.mem_map_of_mem (List.getElem_mem _))
      have hb_mem : Kagey53.leader (blocks[b]'(hblen.symm ▸ hb)) ∈ s :=
        hperm.symm.subset (List.mem_map_of_mem (List.getElem_mem _))
      obtain ⟨ja, hja, hja_eq⟩ := List.mem_iff_getElem.mp ha_mem
      obtain ⟨jb, hjb, hjb_eq⟩ := List.mem_iff_getElem.mp hb_mem
      rw [← hperm.countP_eq, ← hperm.countP_eq, ← hja_eq, ← hjb_eq,
        countP_lt_of_strict hstrict ja hja, countP_lt_of_strict hstrict jb hjb]
      constructor
      · intro hlt; exact List.pairwise_iff_getElem.mp hstrict ja jb hja hjb hlt
      · intro hlt
        by_contra hge
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hgt
        · exact Nat.lt_irrefl _ hlt
        · exact Nat.lt_asymm hlt (List.pairwise_iff_getElem.mp hstrict jb ja hjb hja hgt)
    have hrec_iff : (∀ j (hj : j < i), ranks[j]'(hj.trans hi_r) < ranks[i]'hi_r) ↔
        (∀ j (hj : j < i), Kagey53.leader (blocks[j]'(hblen.symm ▸ hj.trans hi)) <
          Kagey53.leader (blocks[i]'(hblen.symm ▸ hi))) := by
      constructor <;> intro h j hj
      · exact (hord j i (hj.trans hi) hi).mp (h j hj)
      · exact (hord j i (hj.trans hi) hi).mpr (h j hj)
    have hlen1_iff : ((ranks.drop (i + 1)).findIdx (fun x => decide (ranks[i]'hi_r < x)) + 1 = 1) ↔
        (i + 1 = n ∨ ∃ h1 : i + 1 < n,
          Kagey53.leader (blocks[i]'(hblen.symm ▸ hi)) < Kagey53.leader (blocks[i + 1]'(hblen.symm ▸ h1))) := by
      by_cases h1 : i + 1 < n
      · have h1r : i + 1 < ranks.length := hranks_len.symm ▸ h1
        rw [← List.cons_getElem_drop_succ (h := h1r), List.findIdx_cons]
        constructor
        · intro heq
          right; refine ⟨h1, ?_⟩
          by_cases hlt : ranks[i]'hi_r < ranks[i + 1]'h1r
          · exact (hord i (i + 1) hi h1).mp hlt
          · simp [hlt] at heq
        · rintro (heq | ⟨_, hlt⟩)
          · omega
          · have hlt' : ranks[i]'hi_r < ranks[i + 1]'h1r := (hord i (i + 1) hi h1).mpr hlt
            simp [hlt']
      · have heq : i + 1 = n := by omega
        have hdrop : ranks.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop]
        simp [heq]
    have hrank_lt : ranks[i]'hi_r < n := List.mem_range.mp (hranks.subset (List.getElem_mem hi_r))
    have hcol_eq : (rankedDistances[ranks[i]'hi_r]'(hrl.symm ▸ hrank_lt)).2 % k =
        (distances[i]'(hdist_len.symm ▸ hi)).2 % k := by
      obtain ⟨hr, hget⟩ := mergeSort_getElem_rank Prod.fst distances (hdist_fst ▸ hnd_lead)
        (List.getElem_mem (show i < distances.length by rw [hdist_len]; exact hi))
      have hri : ranks[i]'hi_r =
          distances.countP (fun y => decide (y.1 < (distances[i]'(hdist_len.symm ▸ hi)).1)) := by
        simp [ranks]
      have hget' : rankedDistances[ranks[i]'hi_r]'(hrl.symm ▸ hrank_lt) =
          distances[i]'(hdist_len.symm ▸ hi) := by
        simpa [rankedDistances, ← hri] using hget
      rw [hget']
    simp only [hrank_lt, ↓reduceDIte, hcol_eq, Bool.and_assoc, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨hrec_iff.mp h1, hlen1_iff.mp h2, h3⟩,
           fun ⟨h1, h2, h3⟩ => ⟨hrec_iff.mpr h1, hlen1_iff.mpr h2, h3⟩⟩
  -- Express kCycles via cycles_countP_eq_range
  have h_kc : Kagey53.kCycles k π =
      (List.range (k * n)).countP (fun pos =>
        if hpos : pos < k * n then
          decide (∀ j (hj : j < pos), π.val[j]'(hj.trans (hlen_pi.symm ▸ hpos)) < π.val[pos]'(hlen_pi.symm ▸ hpos)) &&
          decide ((π.val.drop (pos + 1)).findIdx (fun x => decide (π.val[pos]'(hlen_pi.symm ▸ hpos) < x)) + 1 = k)
        else false) := by
    unfold Kagey53.kCycles
    have hq : (fun cycle : List Nat => cycle.length == k) =
        (fun c : List Nat => match c with | [] => false | _ :: _ => c.length == k) := by
      funext c; cases c with | nil => simp; omega | cons _ _ => rfl
    rw [hq, cycles_countP_eq_range π.val hnd_pi (fun _ len => len == k)]
    have hrange : List.range π.val.length = List.range (k * n) := by rw [hlen_pi]
    rw [hrange]
    apply List.countP_congr
    intro pos hpos_mem
    have hpos : pos < k * n := List.mem_range.mp hpos_mem
    have hpos' : pos < π.val.length := hlen_pi.symm ▸ hpos
    simp [hpos, hpos']
  rw [h_cfp, h_kc]
  -- Now compare the two countPs by partitioning [0, k*n) into n blocks of length k!
  -- Each block i contributes at most 1 to RHS, and contributes 1 iff block i satisfies LHS!

  -- Actually simpler: prove countP on range (k*n) = sum over i in range n of countP on block i,
  -- and show for each i < n, block i has countP = if (LHS i) then 1 else 0!
  have hsum_lhs : ∀ (l : List Nat) (p : Nat → Bool),
      l.countP p = (l.map (fun x => if p x then 1 else 0)).sum := by
    intro l p
    induction l with
    | nil => simp
    | cons a t ih => simp [List.countP_cons, ih]; split_ifs <;> omega
  rw [hsum_lhs]
  have hsplit : ∀ (m : Nat) (f : Nat → Bool),
      (List.range (k * m)).countP f =
      ((List.range m).map (fun i => ((List.range k).map (fun s => i * k + s)).countP f)).sum := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, List.range_add, List.countP_append, ih, List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      congr 1
      rw [Nat.mul_comm k m]
  rw [hsplit]
  congr 1
  apply List.map_congr_left
  intro i hi_mem
  have hi : i < n := List.mem_range.mp hi_mem
  have hi_b : i < blocks.length := hblen.symm ▸ hi
  set b := blocks[i]'hi_b
  have hbl : b.length = k := hbmem b (List.getElem_mem hi_b)
  have hbne : b ≠ [] := hne b (List.getElem_mem hi_b)
  set si := b.idxOf (Kagey53.leader b)
  have hsi : si < k := by rw [← hbl]; exact List.idxOf_lt_length_iff.mpr (leader_mem hbne)
  -- Helper: any s != si in [0, k) gives false on RHS!
  set fRHS : Nat → Bool := fun pos =>
    if hpos : pos < k * n then
      decide (∀ j (hj : j < pos), π.val[j]'(hj.trans (hlen_pi.symm ▸ hpos)) < π.val[pos]'(hlen_pi.symm ▸ hpos)) &&
      decide ((π.val.drop (pos + 1)).findIdx (fun x => decide (π.val[pos]'(hlen_pi.symm ▸ hpos) < x)) + 1 = k)
    else false
  have hother : ∀ s < k, s ≠ si → fRHS (i * k + s) = false := by
    intro s hs hne_si
    have hpos : i * k + s < k * n := by nlinarith
    have hpos_si' : i * k + si < k * n := by nlinarith
    simp only [fRHS, hpos, ↓reduceDIte, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    obtain ⟨h1, hget1⟩ := flatten_getElem_of_uniform hbmem hi_b hs
    obtain ⟨h2, hget2⟩ := flatten_getElem_of_uniform hbmem hi_b hsi
    have hval1 : π.val[i * k + s]'(hlen_pi.symm ▸ hpos) = b[s]'(hbl.symm ▸ hs) := by
      simpa [hflat] using hget1
    have hval2 : π.val[i * k + si]'(hlen_pi.symm ▸ hpos_si') = Kagey53.leader b := by
      have hb_si : b[si]'(hbl.symm ▸ hsi) = Kagey53.leader b := List.getElem_idxOf _
      have hget2' : π.val[i * k + si]'(hlen_pi.symm ▸ hpos_si') = b[si]'(hbl.symm ▸ hsi) := by
        simpa [hflat, b] using hget2
      exact hget2'.trans hb_si
    have hlt_lead : b[s]'(hbl.symm ▸ hs) < Kagey53.leader b := by
      have hle := le_leader_of_mem (List.getElem_mem (hbl.symm ▸ hs))
      have hne_val : b[s]'(hbl.symm ▸ hs) ≠ Kagey53.leader b := by
        intro heq
        have hnd_b : b.Nodup := (List.nodup_flatten.mp (hflat.symm ▸ hnd_pi)).1 b (List.getElem_mem hi_b)
        have : s = si := by
          rw [show si = b.idxOf (Kagey53.leader b) from rfl, ← heq, List.Nodup.idxOf_getElem hnd_b]
        exact hne_si this
      omega
    rcases lt_or_gt_of_ne hne_si with hlt_s | hgt_s
    · -- s < si: leader appears later in the same block, so next record distance <= si - s < k!
      right
      intro hdist
      have hpos_si'' : i * k + si < k * n := by
        have h1 : (i + 1) * k ≤ n * k := Nat.mul_le_mul_right k hi
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm n k] at h1
        omega
      have hidx_lt : (π.val.drop (i * k + s + 1)).findIdx (fun x => decide (π.val[i * k + s]'(hlen_pi.symm ▸ hpos) < x)) ≤
          si - s - 1 := by
        have hlt_len : si - s - 1 < (π.val.drop (i * k + s + 1)).length := by
          have hld : (π.val.drop (i * k + s + 1)).length = k * n - (i * k + s + 1) := by simp [hlen_pi]
          rw [hld]
          omega
        exact findIdx_le_of_getElem (l := π.val.drop (i * k + s + 1)) (p := fun x => decide (π.val[i * k + s]'(hlen_pi.symm ▸ hpos) < x)) (i := si - s - 1) hlt_len (by
          have heq_pos : i * k + s + 1 + (si - s - 1) = i * k + si := by omega
          simpa [List.getElem_drop, heq_pos, hval1, hval2] using hlt_lead)
      omega
    · -- si < s: leader appeared earlier in the same block, so pos is NOT a record!
      left
      intro hrec
      have hlt_abs := hrec (i * k + si) (by omega)
      rw [hval1, hval2] at hlt_abs
      exact Nat.lt_asymm hlt_lead hlt_abs
  -- Therefore countP on block i equals if fRHS (i * k + si) then 1 else 0!
  have hcount_single : ((List.range k).map (fun s => i * k + s)).countP fRHS =
      if fRHS (i * k + si) then 1 else 0 := by
    rw [List.countP_map]
    have hsplit_r : List.range k = List.range si ++ si :: (List.range k).drop (si + 1) := by
      have h1 := List.take_append_drop si (List.range k)
      rw [List.take_range, Nat.min_eq_left (Nat.le_of_lt hsi), drop_range_eq_cons hsi] at h1
      exact h1.symm
    rw [hsplit_r, List.countP_append, List.countP_cons]
    have hz1 : (List.range si).countP (fRHS ∘ fun s => i * k + s) = 0 := by
      rw [List.countP_eq_zero]
      intro s hs_mem
      have hs : s < si := List.mem_range.mp hs_mem
      simp [hother s (hs.trans hsi) (ne_of_lt hs)]
    have hz2 : ((List.range k).drop (si + 1)).countP (fRHS ∘ fun s => i * k + s) = 0 := by
      rw [List.countP_eq_zero]
      intro s hs_mem
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs_mem
      have hj' : j < k - (si + 1) := by simpa using hj
      have hlt : si + 1 + j < k := by omega
      simp only [List.getElem_drop, List.getElem_range, Function.comp_def]
      simp [hother (si + 1 + j) hlt (by omega)]
    rw [hz1, hz2]
    simp
  rw [hcount_single]
  -- Finally, show fRHS (i * k + si) == LHS(i)!
  have hpos_si : i * k + si < k * n := by nlinarith
  obtain ⟨h2, hget2⟩ := flatten_getElem_of_uniform hbmem hi_b hsi
  have hval_si : π.val[i * k + si]'(hlen_pi.symm ▸ hpos_si) = Kagey53.leader b := by
    have hb_si : b[si]'(hbl.symm ▸ hsi) = Kagey53.leader b := List.getElem_idxOf _
    have hget2' : π.val[i * k + si]'(hlen_pi.symm ▸ hpos_si) = b[si]'(hbl.symm ▸ hsi) := by
      simpa [hflat, b] using hget2
    exact hget2'.trans hb_si
  -- Record equivalence at i * k + si
  have hrec_eq : (∀ j (hj : j < i * k + si), π.val[j]'(hj.trans (hlen_pi.symm ▸ hpos_si)) < Kagey53.leader b) ↔
      (∀ j (hj : j < i), Kagey53.leader (blocks[j]'(hblen.symm ▸ hj.trans hi)) < Kagey53.leader b) := by
    constructor
    · intro h j hj
      have hj_b : j < blocks.length := hblen.symm ▸ hj.trans hi
      set bj := blocks[j]'hj_b
      have hbj_len : bj.length = k := hbmem bj (List.getElem_mem hj_b)
      set sj := bj.idxOf (Kagey53.leader bj)
      have hsj : sj < k := by rw [← hbj_len]; exact List.idxOf_lt_length_iff.mpr (leader_mem (hne bj (List.getElem_mem hj_b)))
      obtain ⟨_, hgetj⟩ := flatten_getElem_of_uniform hbmem hj_b hsj
      have hpos_j : j * k + sj < k * n := by
        have h1 : (j + 1) * k ≤ n * k := Nat.mul_le_mul_right k (hj.trans hi)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm n k] at h1
        omega
      have hvalj : π.val[j * k + sj]'(hlen_pi.symm ▸ hpos_j) = Kagey53.leader bj := by
        have hbj_sj : bj[sj]'(hbj_len.symm ▸ hsj) = Kagey53.leader bj := List.getElem_idxOf _
        have hgetj' : π.val[j * k + sj]'(hlen_pi.symm ▸ hpos_j) = bj[sj]'(hbj_len.symm ▸ hsj) := by
          simpa [hflat, bj] using hgetj
        exact hgetj'.trans hbj_sj
      have hlt_pos : j * k + sj < i * k + si := by
        have h1 : (j + 1) * k ≤ i * k := Nat.mul_le_mul_right k hj
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      simpa [hvalj] using h (j * k + sj) hlt_pos
    · intro h j hj
      have hjd : j / k ≤ i := by
        by_contra hlt
        push Not at hlt
        have h1 : (i + 1) * k ≤ (j / k) * k := Nat.mul_le_mul_right k hlt
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (j / k) k] at h1
        have := Nat.div_add_mod j k
        omega
      have hjm : j % k < k := Nat.mod_lt j hk
      have hj_b : j / k < blocks.length := hblen.symm ▸ by omega
      obtain ⟨_, hgetj⟩ := flatten_getElem_of_uniform hbmem hj_b hjm
      have hj_eq : j / k * k + j % k = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j k
      have hvalj : π.val[j]'(hj.trans (hlen_pi.symm ▸ hpos_si)) =
          (blocks[j / k]'hj_b)[j % k]'(by rw [hbmem _ (List.getElem_mem hj_b)]; exact hjm) := by
        simpa [hflat, hj_eq] using hgetj
      rw [hvalj]
      rcases lt_or_eq_of_le hjd with hlt_d | heq_d
      · exact Nat.lt_of_le_of_lt (le_leader_of_mem (List.getElem_mem _)) (h (j / k) hlt_d)
      · have hjm_lt : j % k < si := by
          have : j / k * k + j % k = j := hj_eq
          rw [heq_d] at this; omega
        have hle := le_leader_of_mem (List.getElem_mem (show j % k < b.length by rw [hbl]; exact hjm))
        have hne_val : b[j % k]'(hbl.symm ▸ hjm) ≠ Kagey53.leader b := by
          intro heq
          have hnd_b : b.Nodup := (List.nodup_flatten.mp (hflat.symm ▸ hnd_pi)).1 b (List.getElem_mem hi_b)
          have : j % k = si := by
            rw [show si = b.idxOf (Kagey53.leader b) from rfl, ← heq, List.Nodup.idxOf_getElem hnd_b]
          omega
        have hbelem : (blocks[j / k]'hj_b)[j % k]'(by rw [hbmem _ (List.getElem_mem hj_b)]; exact hjm) =
            b[j % k]'(hbl.symm ▸ hjm) := by
          subst heq_d; rfl
        rw [hbelem]
        exact Nat.lt_of_le_of_ne hle hne_val
  -- Distance equivalence when i is a record!
  suffices hiff : (fRHS (i * k + si) = true) ↔
      (if hi' : i < n then
        decide (∀ j (hj : j < i), Kagey53.leader (blocks[j]'(hblen.symm ▸ hj.trans hi')) <
          Kagey53.leader (blocks[i]'(hblen.symm ▸ hi'))) &&
        decide (i + 1 = n ∨ ∃ h1 : i + 1 < n,
          Kagey53.leader (blocks[i]'(hblen.symm ▸ hi')) < Kagey53.leader (blocks[i + 1]'(hblen.symm ▸ h1))) &&
        decide ((distances[i]'(hdist_len.symm ▸ hi')).2 % k = 0)
      else false) = true by
    by_cases hf : fRHS (i * k + si) = true
    · rw [hf, hiff.mp hf]
    · have hf' : fRHS (i * k + si) = false := Bool.eq_false_iff.mpr hf
      have hr' : (if hi' : i < n then
          decide (∀ j (hj : j < i), Kagey53.leader (blocks[j]'(hblen.symm ▸ hj.trans hi')) <
            Kagey53.leader (blocks[i]'(hblen.symm ▸ hi'))) &&
          decide (i + 1 = n ∨ ∃ h1 : i + 1 < n,
            Kagey53.leader (blocks[i]'(hblen.symm ▸ hi')) < Kagey53.leader (blocks[i + 1]'(hblen.symm ▸ h1))) &&
          decide ((distances[i]'(hdist_len.symm ▸ hi')).2 % k = 0)
        else false) = false := Bool.eq_false_iff.mpr (fun h => hf (hiff.mpr h))
      rw [hf', hr']
  simp only [fRHS, hpos_si, hi, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, hval_si, hrec_eq]
  -- Under the record hypothesis hrec_i, compute both findIdx and distances[i].2!
  have hdist_when_rec : (∀ j (hj : j < i), Kagey53.leader (blocks[j]'(hblen.symm ▸ hj.trans hi)) < Kagey53.leader b) →
      (distances[i]'(hdist_len.symm ▸ hi)).2 =
        (π.val.drop (i * k + si + 1)).findIdx (fun x => decide (Kagey53.leader b < x)) + 1 := by
    intro hrec_i
    have hfold : ((blocks.take (i + 1)).map Kagey53.leader).foldl max 0 = Kagey53.leader b := by
      have hle_b : ((blocks.take (i + 1)).map Kagey53.leader).foldl max 0 ≤ Kagey53.leader b := by
        apply leader_le_of_forall
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨bj, hbj, rfl⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hbj
        have hj_lt : j < i + 1 := by
          have : (blocks.take (i + 1)).length = i + 1 := by simp [hblen]; omega
          omega
        simp only [List.getElem_take]
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj_lt) with hlt | rfl
        · exact Nat.le_of_lt (hrec_i j hlt)
        · exact le_rfl
      have hge_b : Kagey53.leader b ≤ ((blocks.take (i + 1)).map Kagey53.leader).foldl max 0 := by
        apply le_leader_of_mem
        rw [List.mem_map]
        refine ⟨b, ?_, rfl⟩
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [hblen]; omega, by simp [b]⟩
      exact Nat.le_antisymm hle_b hge_b
    have hd := leaderDistances_getElem k 0 blocks i hi_b
    have hd2 : (distances[i]'(hdist_len.symm ▸ hi)).2 =
        k + ((blocks.drop (i + 1)).flatten).findIdx (fun x => decide (Kagey53.leader b < x)) - si := by
      have := congrArg Prod.snd hd
      simpa [distances, Kagey53.distanceFromBlockStart, ← List.map_take, hfold, b, si] using this
    rw [hd2]
    -- Split π.val.drop (i * k + si + 1) = b.drop (si + 1) ++ (blocks.drop (i + 1)).flatten!
    have hdrop_split : π.val.drop (i * k + si + 1) = b.drop (si + 1) ++ (blocks.drop (i + 1)).flatten := by
      rw [← hflat, show i * k + si + 1 = i * k + (si + 1) by omega, ← List.drop_drop,
        flatten_drop_of_uniform hbmem i]
      rw [← List.cons_getElem_drop_succ (h := hi_b), List.flatten_cons]
      rw [List.drop_append_of_le_length (by rw [show blocks[i]'hi_b = b from rfl, hbl]; omega)]
    rw [hdrop_split]
    have hall_false : ∀ x ∈ b.drop (si + 1), decide (Kagey53.leader b < x) = false := by
      intro x hx
      have hle := le_leader_of_mem (List.mem_of_mem_drop hx)
      simp; omega
    rw [findIdx_append_of_forall_false _ _ _ hall_false]
    have hbl_drop : (b.drop (si + 1)).length = k - (si + 1) := by simp [hbl]
    rw [hbl_drop]
    omega
  constructor
  · rintro ⟨hrec_i, hdist_k⟩
    have hd_eq := hdist_when_rec hrec_i
    refine ⟨⟨hrec_i, ?_⟩, by rw [hd_eq, hdist_k, Nat.mod_self]⟩
    by_cases h1 : i + 1 < n
    · right; refine ⟨h1, ?_⟩
      -- Since findIdx + 1 = k, the next element > leader b occurs at (i+1)*k + si, which is inside blocks[i+1]!
      have hpos_next : i * k + si + 1 + (k - 1) = (i + 1) * k + si := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hpos_next_lt : (i + 1) * k + si < k * n := by
        have h2 : (i + 1 + 1) * k ≤ n * k := Nat.mul_le_mul_right k h1
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm n k] at h2
        omega
      have hlt_drop : (π.val.drop (i * k + si + 1)).findIdx (fun x => decide (Kagey53.leader b < x)) <
          (π.val.drop (i * k + si + 1)).length := by
        have hld : (π.val.drop (i * k + si + 1)).length = k * n - (i * k + si + 1) := by simp [hlen_pi]
        rw [hld]
        omega
      have hgt_elem := List.findIdx_getElem (w := hlt_drop)
      simp only [List.getElem_drop, decide_eq_true_eq] at hgt_elem
      have hidx_eq : (π.val.drop (i * k + si + 1)).findIdx (fun x => decide (Kagey53.leader b < x)) = k - 1 := by omega
      have hgt_next : Kagey53.leader b < π.val[(i + 1) * k + si]'(hlen_pi.symm ▸ hpos_next_lt) := by
        simpa [hidx_eq, hpos_next] using hgt_elem
      obtain ⟨_, hget_next⟩ := flatten_getElem_of_uniform hbmem (hblen.symm ▸ h1) hsi
      rw [show π.val[(i + 1) * k + si]'(hlen_pi.symm ▸ hpos_next_lt) =
          (blocks[i + 1]'(hblen.symm ▸ h1))[si]'(by rw [hbmem _ (List.getElem_mem _)]; exact hsi) by
        simpa [hflat] using hget_next] at hgt_next
      exact Nat.lt_of_lt_of_le hgt_next (le_leader_of_mem (List.getElem_mem _))
    · left; omega
  · rintro ⟨⟨hrec_i, hnext⟩, hmod0⟩
    refine ⟨hrec_i, ?_⟩
    have hd_eq := hdist_when_rec hrec_i
    rw [← hd_eq]
    have hd := leaderDistances_getElem k 0 blocks i hi_b
    have hd2 : (distances[i]'(hdist_len.symm ▸ hi)).2 =
        k + ((blocks.drop (i + 1)).flatten).findIdx (fun x => decide (Kagey53.leader b < x)) - si := by
      have hfold : ((blocks.take (i + 1)).map Kagey53.leader).foldl max 0 = Kagey53.leader b := by
        apply Nat.le_antisymm
        · apply leader_le_of_forall
          intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨bj, hbj, rfl⟩
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hbj
          have hj_lt : j < i + 1 := by
            have : (blocks.take (i + 1)).length = i + 1 := by simp [hblen]; omega
            omega
          simp only [List.getElem_take]
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj_lt) with hlt | rfl
          · exact Nat.le_of_lt (hrec_i j hlt)
          · exact le_rfl
        · apply le_leader_of_mem; rw [List.mem_map]; refine ⟨b, ?_, rfl⟩
          rw [List.mem_iff_getElem]; exact ⟨i, by simp [hblen]; omega, by simp [b]⟩
      have := congrArg Prod.snd hd
      simpa [distances, Kagey53.distanceFromBlockStart, ← List.map_take, hfold, b, si] using this
    rcases hnext with hend | ⟨h1, hlt_next⟩
    · have hdrop_nil : (blocks.drop (i + 1)).flatten = [] := by
        rw [List.drop_eq_nil_of_le (by omega)]; rfl
      rw [hdrop_nil] at hd2
      simp only [List.findIdx_nil, Nat.add_zero] at hd2
      rw [hd2] at hmod0 ⊢
      have hpos_d : 0 < k - si := by omega
      have hle_k : k - si ≤ k := Nat.sub_le k si
      rcases eq_or_lt_of_le hle_k with heq | hlt
      · exact heq
      · rw [Nat.mod_eq_of_lt hlt] at hmod0; omega
    · have hfind_lt : ((blocks.drop (i + 1)).flatten).findIdx (fun x => decide (Kagey53.leader b < x)) < k := by
        rw [← List.cons_getElem_drop_succ (h := hblen.symm ▸ h1), List.flatten_cons]
        set b1 := blocks[i + 1]'(hblen.symm ▸ h1)
        have hb1_len : b1.length = k := hbmem b1 (List.getElem_mem _)
        have hmem_l : Kagey53.leader b1 ∈ b1 := leader_mem (hne b1 (List.getElem_mem _))
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem_l
        have hle := findIdx_le_of_getElem (l := b1 ++ (blocks.drop (i + 1 + 1)).flatten)
          (p := fun x => decide (Kagey53.leader b < x)) (i := j)
          (by simp; omega)
          (by rw [List.getElem_append_left hj]; simpa [hjeq] using hlt_next)
        omega
      rw [hd2] at hmod0 ⊢
      set d := k + ((blocks.drop (i + 1)).flatten).findIdx (fun x => decide (Kagey53.leader b < x)) - si
      have hd_pos : 0 < d := by omega
      have hd_lt : d < 2 * k := by omega
      have hdiv := Nat.div_add_mod d k
      rw [hmod0, Nat.add_zero] at hdiv
      have hq : d / k = 1 := by
        have hq1 : 1 ≤ d / k := by
          by_contra h0
          have h0' : d / k = 0 := Nat.eq_zero_of_not_pos h0
          rw [h0', Nat.mul_zero] at hdiv; omega
        have hq2 : d / k ≤ 1 := by
          by_contra h2
          have h2' : 2 ≤ d / k := Nat.lt_of_not_le h2
          have hm : k * 2 ≤ k * (d / k) := Nat.mul_le_mul_left k h2'
          rw [hdiv] at hm; omega
        exact Nat.le_antisymm hq2 hq1
      rw [hq, Nat.mul_one] at hdiv
      exact hdiv.symm

theorem wishpool_solution : wishpool_target_prop := by
  intro k n hk _hn input
  obtain ⟨δ, σ, henc, hδ⟩ := encode_ok hk input.1
  obtain ⟨π', hdec⟩ := decode_ok hδ input.2
  refine ⟨(π', σ), ?_, ?_, ?_, ?_⟩
  · unfold Kagey53.swapStatistics
    simp [Bind.bind, Option.bind, henc, hdec]
  · have henc' := encode_decode hk hδ input.2 hdec
    exact (kCycles_eq_coloredFixedPoints hk π' henc').symm
  · exact kCycles_eq_coloredFixedPoints hk input.1 henc
  · have henc' := encode_decode hk hδ input.2 hdec
    have hdec' := decode_encode hk input.1 henc
    unfold Kagey53.swapStatistics
    simp [Bind.bind, Option.bind, henc', hdec']
