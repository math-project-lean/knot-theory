import KnotHolonomy.ProofExecution20261113.OriginalASDFirstOrderConnectionProductsHaveTheirActualOrderedSobolevJets
import KnotHolonomy.ProofExecution20261113.OriginalASDZeroOrderConnectionProductsHaveTheirActualOrderedSobolevJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothMatrixCoefficientsMultiplyTheSameOrderedWeakJets

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDWeightedConnectionDifferenceHasAllItsActualWeakProductJets

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1438:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1438_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_99b45cfb33da_B1438_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"


private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev Word := List (Fin 4)
private abbrev Color (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev mu (O : Set E4) : Measure E4 := (volume : Measure E4).restrict O
private abbrev Tower (d : ℕ) (O : Set E4) := Word → Lp (Color d) 2 (mu O)
private abbrev Field (d : ℕ) := Word → E4 → Color d
private abbrev End (d : ℕ) := Color d →L[ℝ] Color d
private abbrev Axis (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)
private abbrev OpenBox : Set E4 := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi}
private abbrev deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (v : E4 → F) (x : E4) : F := fderiv ℝ v x (Axis i)
private abbrev Test (d : ℕ) (O : Set E4) (v : E4 → Color d) :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O
private def pairing {d : ℕ} (O : Set E4) (f v : E4 → Color d) : ℝ :=
  ∫ x, inner ℝ (f x) (v x) ∂(mu O)
private abbrev WeakJet (d : ℕ) (O : Set E4) (m : ℕ) (y : Tower d O) :=
  ∀ (w : Word) (i : Fin 4), w.length < m → ∀ v, Test d O v →
    pairing O (fun x => y (i :: w) x) v = -pairing O (fun x => y w x) (deriv i v)

private abbrev read {d : ℕ} {O : Set E4} (y : Tower d O) : Field d := fun w x => y w x

private abbrev iterEnd {d : ℕ} (w : Word) (M : E4 → End d) : E4 → End d :=
  w.foldr deriv M
private abbrev shift {d : ℕ} (i : Fin 4) (f : Field d) : Field d := fun w => f (w ++ [i])
private abbrev smulM {d : ℕ} (c : E4 → ℝ) (x : E4) : End d :=
  c x • ContinuousLinearMap.id ℝ (Color d)

private def splitWord (w : Word) : List (Word × Word) :=
  w.foldr (fun i s => (s.map fun p => (i :: p.1,p.2)) ++ (s.map fun p => (p.1,i :: p.2))) [([],[])]

private theorem split_length_eq (w : Word) (p : Word × Word) (hp : p ∈ splitWord w) :
    p.1.length + p.2.length = w.length := by
  induction w generalizing p with
  | nil =>
    have he : p = ([],[]) := List.mem_singleton.mp hp
    rw [he]
    rfl
  | cons i w ih =>
    change p ∈ (splitWord w).map (fun q => (i :: q.1,q.2)) ++
      (splitWord w).map (fun q => (q.1,i :: q.2)) at hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      have h := ih q hq
      simp only [List.length_cons]
      omega
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      have h := ih q hq
      simp only [List.length_cons]
      omega


private def wordMass (n : ℕ) (f : Word → ℝ) : ℝ :=
  ∑ k : Fin (n+1), ∑ j : Fin k.val → Fin 4, f (List.ofFn j)

private theorem wordMass_nonneg (n : ℕ) {f : Word → ℝ} (hf : ∀ w, 0 ≤ f w) :
    0 ≤ wordMass n f := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hf _

private theorem word_le_mass (n : ℕ) (f : Word → ℝ) (hf : ∀ w, 0 ≤ f w)
    (w : Word) (hw : w.length ≤ n) : f w ≤ wordMass n f := by
  let k : Fin (n+1) := ⟨w.length,Nat.lt_succ_of_le hw⟩
  have h₁ : f (List.ofFn w.get) ≤ ∑ j : Fin k.val → Fin 4, f (List.ofFn j) :=
    Finset.single_le_sum (f := fun j : Fin k.val → Fin 4 => f (List.ofFn j))
      (fun j _ => hf _) (Finset.mem_univ w.get)
  rw [List.ofFn_get] at h₁
  exact h₁.trans (Finset.single_le_sum
    (f := fun k : Fin (n+1) => ∑ j : Fin k.val → Fin 4, f (List.ofFn j))
    (fun k _ => Finset.sum_nonneg fun j _ => hf _) (Finset.mem_univ k))


private theorem restrict_read_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ ν : Measure E4} (h : ν ≤ μ) :
    ∃ R : Lp F 2 μ →L[ℝ] Lp F 2 ν,
      (∀ f : Lp F 2 μ, (fun x => R f x) =ᵐ[ν] fun x => f x) ∧
      ∀ f : Lp F 2 μ, ‖R f‖ ≤ ‖f‖ := by
  have h' : ν ≤ (1 : ℝ≥0∞) • μ := by simpa only [one_smul] using h
  let R : Lp F 2 μ →L[ℝ] Lp F 2 ν := Lp.LpToLpOfMeasureLeSMul (by simp) h'
  have hR : ‖R‖ ≤ 1 := by
    simpa only [R,ENNReal.toReal_one,Real.one_rpow] using
      (Lp.norm_LpToLpOfMeasureLeSMul_le (E := F) (p := 2) (by simp) h')
  refine ⟨R,fun f => Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) h' f,fun f => ?_⟩
  exact (R.le_opNorm f).trans (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right hR (norm_nonneg f)))

private theorem wordMass_bound (n : ℕ) {f : Word → ℝ} (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ w, w.length ≤ n → f w ≤ M) :
    wordMass n f ≤ (1 + wordMass n (fun _ => 1)) * M := by
  have hs : wordMass n f ≤ wordMass n (fun _ => M) :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ =>
      h _ (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ j.isLt)
  have he : wordMass n (fun _ => M) = wordMass n (fun _ => 1) * M := by
    simp only [wordMass,Finset.sum_mul,one_mul]
  rw [he] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hM)

private abbrev Mass {d : ℕ} {O : Set E4} (m : ℕ) (y : Tower d O) : ℝ :=
  wordMass m (fun w => ‖y w‖)
private abbrev countWords (m : ℕ) : ℝ := 1 + wordMass m (fun _ => 1)
private theorem mass_nonneg {d : ℕ} {O : Set E4} (m : ℕ) (y : Tower d O) : 0 ≤ Mass m y :=
  wordMass_nonneg _ (fun _ => norm_nonneg _)
private theorem countWords_pos (m : ℕ) : 0 < countWords m :=
  add_pos_of_pos_of_nonneg zero_lt_one (wordMass_nonneg _ (fun _ => zero_le_one))

private theorem weak_mono {d m n : ℕ} {O : Set E4} {y : Tower d O}
    (h : WeakJet d O n y) (hm : m ≤ n) : WeakJet d O m y :=
  fun w i hw => h w i (hw.trans_le hm)

private theorem test_derivative {d : ℕ} {O : Set E4} {v : E4 → Color d}
    (hv : Test d O v) (i : Fin 4) : Test d O (deriv i v) := by
  have hSub : tsupport (deriv i v) ⊆ tsupport v := tsupport_fderiv_apply_subset ℝ (Axis i)
  exact ⟨(hv.1.fderiv_right (by simp)).clm_apply contDiff_const,
    hv.2.1.of_isClosed_subset (isClosed_tsupport _) hSub, hSub.trans hv.2.2⟩

private theorem test_memLp {d : ℕ} {O : Set E4} {v : E4 → Color d}
    (hv : Test d O v) : MemLp v 2 (mu O) :=
  hv.1.continuous.memLp_of_hasCompactSupport hv.2.1

private theorem pair_ae {d : ℕ} {O : Set E4} {f g : E4 → Color d}
    (h : f =ᵐ[mu O] g) (v : E4 → Color d) : pairing O f v = pairing O g v :=
  integral_congr_ae (h.mono fun x hx => congrArg (fun z => inner ℝ z (v x)) hx)

private theorem pair_restrict {d : ℕ} {O V : Set E4} (hVO : V ⊆ O)
    (f v : E4 → Color d) (hv : tsupport v ⊆ V) : pairing V f v = pairing O f v := by
  have hp : ∀ x, x ∉ V → inner ℝ (f x) (v x) = 0 := by
    intro x hx
    have hvx : v x = 0 := Function.notMem_support.mp (fun hs => hx (hv (subset_tsupport _ hs)))
    rw [hvx, inner_zero_right]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hp).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hp x (fun hs => hx (hVO hs)))).symm

private theorem restrict_tower {d m : ℕ} {O V : Set E4} (hVO : V ⊆ O)
    (y : Tower d O) (hy : WeakJet d O m y) :
    ∃ z : Tower d V, WeakJet d V m z ∧
      (∀ w, read z w =ᵐ[mu V] read y w) ∧
      ∀ w, ‖z w‖ ≤ ‖y w‖ := by
  have hm : mu V ≤ mu O := Measure.restrict_mono hVO le_rfl
  obtain ⟨restrict,hread,hnorm⟩ := restrict_read_clm (F := Color d) hm
  let z : Tower d V := fun w => restrict (y w)
  have hx (w : Word) : read z w =ᵐ[mu V] read y w := hread (y w)
  refine ⟨z,?_,hx,fun w => hnorm (y w)⟩
  intro w i hw v hv
  change pairing V (read z (i :: w)) v = -pairing V (read z w) (deriv i v)
  rw [pair_ae (hx (i :: w)),pair_ae (hx w),pair_restrict hVO _ _ hv.2.2,
    pair_restrict hVO _ _ (test_derivative hv i).2.2]
  exact hy w i hw v ⟨hv.1,hv.2.1,hv.2.2.trans hVO⟩

private theorem pair_integrable {d : ℕ} {O : Set E4} {f v : E4 → Color d}
    (hf : MemLp f 2 (mu O)) (hv : MemLp v 2 (mu O)) :
    Integrable (fun x => inner ℝ (f x) (v x)) (mu O) :=
  (hf.norm.integrable_mul hv.norm).mono' (hf.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (Eventually.of_forall fun x => norm_inner_le_norm (f x) (v x))

private theorem pair_lp_add {d : ℕ} {O : Set E4} (f g : Lp (Color d) 2 (mu O))
    {v : E4 → Color d} (hv : MemLp v 2 (mu O)) :
    pairing O (fun x => (f + g) x) v = pairing O f v + pairing O g v := by
  calc
    _ = pairing O (fun x => f x + g x) v := pair_ae (Lp.coeFn_add f g) v
    _ = _ := by
      unfold pairing
      simp only [inner_add_left]
      exact integral_add (pair_integrable (Lp.memLp f) hv) (pair_integrable (Lp.memLp g) hv)

private theorem pair_lp_neg {d : ℕ} {O : Set E4} (f : Lp (Color d) 2 (mu O))
    (v : E4 → Color d) : pairing O (fun x => (-f) x) v = -pairing O f v := by
  calc
    _ = pairing O (fun x => -(f x)) v := pair_ae (Lp.coeFn_neg f) v
    _ = _ := by simp only [pairing, inner_neg_left, integral_neg]

private theorem pair_lp_zero {d : ℕ} {O : Set E4} (v : E4 → Color d) :
    pairing O (fun x => (0 : Lp (Color d) 2 (mu O)) x) v = 0 := by
  have h : pairing O (fun x => (0 : Lp (Color d) 2 (mu O)) x)
      v = pairing O (fun _ => 0) v := pair_ae (Lp.coeFn_zero (Color d) 2 (mu O)) v
  rw [h]
  simp [pairing]

private theorem weak_add {d m : ℕ} {O : Set E4} {y z : Tower d O}
    (hy : WeakJet d O m y) (hz : WeakJet d O m z) : WeakJet d O m (y + z) := by
  intro w i hw v hv
  change pairing O (fun x => (y (i :: w) + z (i :: w)) x) v =
    -pairing O (fun x => (y w + z w) x) (deriv i v)
  rw [pair_lp_add _ _ (test_memLp hv),pair_lp_add _ _ (test_memLp (test_derivative hv i)),
    hy w i hw v hv,hz w i hw v hv]
  ring

private theorem weak_neg {d m : ℕ} {O : Set E4} {y : Tower d O}
    (hy : WeakJet d O m y) : WeakJet d O m (-y) := by
  intro w i hw v hv
  change pairing O (fun x => (-y (i :: w)) x) v =
    -pairing O (fun x => (-y w) x) (deriv i v)
  rw [pair_lp_neg,pair_lp_neg,hy w i hw v hv]

private def Packet (d : ℕ) (O : Set E4) (m : ℕ) (f : Field d) (K : ℝ) : Prop :=
  ∃ y : Tower d O, WeakJet d O m y ∧
    ∀ w : Word, w.length ≤ m → read y w =ᵐ[mu O] f w ∧ ‖y w‖ ≤ K

private theorem packet_mono {d m : ℕ} {O : Set E4} {f : Field d} {K M : ℝ}
    (h : Packet d O m f K) (hKM : K ≤ M) : Packet d O m f M := by
  obtain ⟨y,hy,hv⟩ := h
  exact ⟨y,hy,fun w hw => ⟨(hv w hw).1,((hv w hw).2).trans hKM⟩⟩

private theorem packet_values {d m : ℕ} {O : Set E4} {f g : Field d} {K : ℝ}
    (h : Packet d O m f K) (hfg : ∀ w : Word, w.length ≤ m → f w =ᵐ[mu O] g w) :
    Packet d O m g K := by
  obtain ⟨y,hy,hv⟩ := h
  exact ⟨y,hy,fun w hw => ⟨((hv w hw).1).trans (hfg w hw),(hv w hw).2⟩⟩

private theorem packet_of_tower {d m n : ℕ} {O : Set E4} (y : Tower d O)
    (hy : WeakJet d O n y) (hm : m ≤ n) : Packet d O m (read y) (Mass n y) :=
  ⟨y,weak_mono hy hm,fun w hw =>
    ⟨EventuallyEq.rfl,word_le_mass _ _ (fun _ => norm_nonneg _) w (hw.trans hm)⟩⟩

private theorem packet_restrict {d m : ℕ} {O V : Set E4} {f : Field d} {K : ℝ}
    (hVO : V ⊆ O) (h : Packet d O m f K) : Packet d V m f K := by
  obtain ⟨y,hy,hv⟩ := h
  obtain ⟨z,hz,hread,hnorm⟩ := restrict_tower hVO y hy
  have hm : mu V ≤ mu O := Measure.restrict_mono hVO le_rfl
  refine ⟨z,hz,fun w hw => ⟨(hread w).trans (hm.absolutelyContinuous.ae_le (hv w hw).1),
    (hnorm w).trans (hv w hw).2⟩⟩

private theorem packet_zero {d m : ℕ} {O : Set E4} : Packet d O m 0 0 := by
  refine ⟨0,?_,fun _ _ => ⟨Lp.coeFn_zero (Color d) 2 (mu O),by simp⟩⟩
  intro w i hw v hv
  change pairing O (fun x => (0 : Lp (Color d) 2 (mu O)) x) v =
    -pairing O (fun x => (0 : Lp (Color d) 2 (mu O)) x) (deriv i v)
  rw [pair_lp_zero,pair_lp_zero,neg_zero]

private theorem packet_add {d m : ℕ} {O : Set E4} {f g : Field d} {K M : ℝ}
    (hf : Packet d O m f K) (hg : Packet d O m g M) : Packet d O m (f + g) (K + M) := by
  obtain ⟨y,hy,hv⟩ := hf
  obtain ⟨z,hz,hu⟩ := hg
  refine ⟨y + z,weak_add hy hz,?_⟩
  intro w hw
  refine ⟨(Lp.coeFn_add (y w) (z w)).trans ((hv w hw).1.add (hu w hw).1),?_⟩
  exact (norm_add_le (y w) (z w)).trans (add_le_add (hv w hw).2 (hu w hw).2)

private theorem packet_neg {d m : ℕ} {O : Set E4} {f : Field d} {K : ℝ}
    (hf : Packet d O m f K) : Packet d O m (-f) K := by
  obtain ⟨y,hy,hv⟩ := hf
  refine ⟨-y,weak_neg hy,?_⟩
  intro w hw
  exact ⟨(Lp.coeFn_neg (y w)).trans ((hv w hw).1.neg),by simpa only [Pi.neg_apply,norm_neg] using (hv w hw).2⟩

private theorem packet_sub {d m : ℕ} {O : Set E4} {f g : Field d} {K M : ℝ}
    (hf : Packet d O m f K) (hg : Packet d O m g M) : Packet d O m (f - g) (K + M) :=
  by simpa only [sub_eq_add_neg] using packet_add hf (packet_neg hg)

private theorem packet_finset_sum {d m : ℕ} {O : Set E4} {I : Type*}
    (s : Finset I) (f : I → Field d) (C : I → ℝ)
    (h : ∀ i ∈ s, Packet d O m (f i) (C i)) :
    Packet d O m (∑ i ∈ s, f i) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (packet_zero (d := d) (m := m) (O := O))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact packet_add (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

run_cmd recordBoundary "RESTRICTION_OF_LITERAL_WEAK_JETS_AND_FINITE_SUMS"

private abbrev Mmul {d : ℕ} (M : E4 → End d) (f : Field d) : Field d := fun w x =>
  ((splitWord w).map fun p => iterEnd p.1 M x (f p.2 x)).sum
private abbrev bracket {d : ℕ} (T : Color d →L[ℝ] Color d →L[ℝ] Color d)
    (f g : Field d) : Field d := fun w x =>
  ((splitWord w).map fun p => T (f p.1 x) (g p.2 x)).sum
private abbrev IdField (d : ℕ) : E4 → End d :=
  fun _ => ContinuousLinearMap.id ℝ (Color d)

private theorem constant_identity_derivative {d : ℕ} (i : Fin 4) (w : Word) :
    iterEnd (i :: w) (IdField d) = fun _ => 0 := by
  induction w generalizing i with
  | nil =>
    funext x
    simp [iterEnd,deriv]
  | cons j w ih =>
    change deriv i (iterEnd (j :: w) (IdField d)) = _
    rw [ih j]
    funext x
    simp [deriv]

private theorem mmul_id {d : ℕ} (f : Field d) : Mmul (IdField d) f = f := by
  funext w x
  induction w generalizing f with
  | nil => simp [Mmul,splitWord,iterEnd,IdField]
  | cons i w ih =>
    change (List.map (fun p : Word × Word => iterEnd p.1 (IdField d) x (f p.2 x))
      (((splitWord w).map fun p => (i :: p.1,p.2)) ++
        ((splitWord w).map fun p => (p.1,i :: p.2)))).sum = _
    rw [List.map_append,List.map_map,List.map_map,List.sum_append]
    change (List.map (fun p : Word × Word => iterEnd (i :: p.1) (IdField d) x (f p.2 x))
      (splitWord w)).sum + Mmul (IdField d) (fun t => f (i :: t)) w x = _
    have hzero : (splitWord w).map
        (fun p => iterEnd (i :: p.1) (IdField d) x (f p.2 x)) =
        (splitWord w).map (fun _ => (0 : Color d)) := by
      apply List.map_congr_left
      intro q _
      rw [constant_identity_derivative]
      rfl
    rw [hzero,List.sum_map_zero,zero_add]
    exact ih (fun w => f (i :: w))

private theorem ae_list_sum {d : ℕ} {O : Set E4} {J : Type*}
    (s : List J) (f g : J → E4 → Color d)
    (h : ∀ j ∈ s, f j =ᵐ[mu O] g j) :
    (fun x => (s.map (fun j => f j x)).sum) =ᵐ[mu O]
      (fun x => (s.map (fun j => g j x)).sum) := by
  induction s with
  | nil => exact EventuallyEq.rfl
  | cons j s ih =>
    filter_upwards [h j (List.mem_cons_self ..),ih (fun k hk => h k (List.mem_cons_of_mem j hk))]
      with x hx hy
    simp only [List.map_cons,List.sum_cons,hx,hy]

private theorem mmul_eq {d m : ℕ} {O : Set E4} {f g : Field d}
    (M : E4 → End d) (h : ∀ w : Word, w.length ≤ m → f w =ᵐ[mu O] g w) :
    ∀ w : Word, w.length ≤ m → Mmul M f w =ᵐ[mu O] Mmul M g w := by
  intro w hw
  apply ae_list_sum
  intro p hp
  have he := split_length_eq w p hp
  filter_upwards [h p.2 (by omega)] with x hx
  rw [hx]

private theorem bracket_eq {d m : ℕ} {O : Set E4} {f f' g g' : Field d}
    (T : Color d →L[ℝ] Color d →L[ℝ] Color d)
    (hf : ∀ w : Word, w.length ≤ m → f w =ᵐ[mu O] f' w)
    (hg : ∀ w : Word, w.length ≤ m → g w =ᵐ[mu O] g' w) :
    ∀ w : Word, w.length ≤ m → bracket T f g w =ᵐ[mu O] bracket T f' g' w := by
  intro w hw
  apply ae_list_sum
  intro p hp
  have he := split_length_eq w p hp
  filter_upwards [hf p.1 (by omega),hg p.2 (by omega)] with x h₁ h₂
  rw [h₁,h₂]

private theorem packet_from_fin_bound {d m : ℕ} {O : Set E4} {f : Field d} {K : ℝ}
    (y : Tower d O) (hy : WeakJet d O m y)
    (hr : ∀ w : Word, w.length ≤ m → read y w =ᵐ[mu O] f w)
    (hb : ∀ (k : ℕ) (i : Fin k → Fin 4), k ≤ m → ‖y (List.ofFn i)‖ ≤ K) :
    Packet d O m f K := by
  refine ⟨y,hy,fun w hw => ⟨hr w hw,?_⟩⟩
  simpa only [List.ofFn_get] using hb w.length w.get hw

private theorem packet_nonneg {d m : ℕ} {O : Set E4} {f : Field d} {K : ℝ}
    (h : Packet d O m f K) : 0 ≤ K := by
  obtain ⟨y,_,hv⟩ := h
  exact (norm_nonneg (y [])).trans (hv [] (by simp)).2

private theorem smooth_rule (d : ℕ) (U : Set E4) (x₀ : E4) (R : ℝ)
    (hU : IsOpen U) (hR : 0 < R) (hcl : Metric.closedBall x₀ R ⊆ U)
    (M : E4 → End d) (hM : ContDiffOn ℝ ∞ M U) (m : ℕ) :
    let O := Metric.ball x₀ R
    ∃ C > (0 : ℝ), ∀ (f : Field d) (K : ℝ), Packet d O m f K →
      Packet d O m (Mmul M f) (C * K) := by
  intro O
  obtain ⟨D,hD,hMul⟩ :=
    OriginalASDSmoothMatrixCoefficientsMultiplyTheSameOrderedWeakJets.the_same_smooth_matrix_coefficients_multiply_all_the_original_ordered_L2_weak_jets
      d d U x₀ R hU hR hcl M hM m
  refine ⟨D * countWords m,mul_pos hD (countWords_pos _),?_⟩
  intro f K hp
  have hK := packet_nonneg hp
  obtain ⟨y,hy,hr⟩ := hp
  obtain ⟨q,hq,hRead,hBound⟩ := hMul y hy
  have hMass : Mass m y ≤ countWords m * K :=
    wordMass_bound m K hK (fun w hw => (hr w hw).2)
  refine packet_from_fin_bound q hq
    (fun w hw => (hRead w hw).trans (mmul_eq M (fun i hi => (hr i hi).1) w hw)) ?_
  intro k i hk
  calc
    ‖q (List.ofFn i)‖ ≤ D * Mass m y := hBound k i hk
    _ ≤ D * (countWords m * K) := mul_le_mul_of_nonneg_left hMass hD.le
    _ = _ := by rw [mul_assoc]

private theorem bracket_rule (d : ℕ) (x₀ : E4) (R r : ℝ)
    (hr : 0 < r) (hrr : r < R) (hBox : Metric.closedBall x₀ R ⊆ OpenBox)
    (U : Set E4) (hU : IsOpen U) (hcl : Metric.closedBall x₀ R ⊆ U)
    (T : Color d →L[ℝ] Color d →L[ℝ] Color d) (s m : ℕ) (hs : 4 ≤ s) (hm : m < s) :
    let O := Metric.ball x₀ R
    let V := Metric.ball x₀ r
    ∃ C > (0 : ℝ), ∀ (f g : Field d) (A B : ℝ), Packet d O s f A →
      Packet d O m g B → Packet d V m (bracket T f g) (C * A * B) := by
  intro O V
  obtain ⟨D,hD,hProduct⟩ :=
    OriginalASDZeroOrderConnectionProductsHaveTheirActualOrderedSobolevJets.the_same_smoothly_weighted_zero_order_bilinear_products_have_all_their_ordered_weak_jets
      d d d x₀ R r hr hrr hBox U hU hcl (IdField d) (IdField d)
      contDiffOn_const contDiffOn_const s m hs hm
  let C := D * (1 + ‖T‖) * countWords s * countWords m
  have hT : 0 < 1 + ‖T‖ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg T)
  refine ⟨C,mul_pos (mul_pos (mul_pos hD hT) (countWords_pos s)) (countWords_pos m),?_⟩
  intro f g A B hF hG
  have ha := packet_nonneg hF
  have hb := packet_nonneg hG
  obtain ⟨y,hy,hyread⟩ := hF
  obtain ⟨z,hz,hzread⟩ := hG
  obtain ⟨q,hq,hRead,hBound⟩ := hProduct T y z hy hz
  have hMassY : Mass s y ≤ countWords s * A :=
    wordMass_bound s A ha (fun w hw => (hyread w hw).2)
  have hMassZ : Mass m z ≤ countWords m * B :=
    wordMass_bound m B hb (fun w hw => (hzread w hw).2)
  have hv (w : Word) (hw : w.length ≤ m) :
      read q w =ᵐ[mu V] bracket T (read y) (read z) w := by
    have h := hRead w hw
    change read q w =ᵐ[mu V] Mmul (IdField d) (bracket T (read y) (Mmul (IdField d) (read z))) w at h
    simpa only [mmul_id] using h
  have hle : mu V ≤ mu O := Measure.restrict_mono (Metric.ball_subset_ball hrr.le) le_rfl
  refine packet_from_fin_bound q hq (fun w hw => (hv w hw).trans
    (bracket_eq T
      (fun v hv => hle.absolutelyContinuous.ae_le (hyread v (hv.trans hm.le)).1)
      (fun v hv => hle.absolutelyContinuous.ae_le (hzread v hv).1) w hw)) ?_
  intro k i hk
  calc
    ‖q (List.ofFn i)‖ ≤ D * ‖T‖ * Mass s y * Mass m z := hBound k i hk
    _ ≤ D * (1 + ‖T‖) * (countWords s * A) * (countWords m * B) := by
      have hTle : ‖T‖ ≤ 1 + ‖T‖ := le_add_of_nonneg_left zero_le_one
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hTle hD.le) hMassY
          (mass_nonneg _ _) (mul_nonneg hD.le hT.le))
        hMassZ (mass_nonneg _ _) (mul_nonneg (mul_nonneg hD.le hT.le)
          (mul_nonneg (countWords_pos s).le ha))
    _ = C * A * B := by dsimp [C]; ring

run_cmd recordBoundary "EXACT_SMOOTH_MULTIPLICATION_AND_ZERO_ORDER_BRACKET_RULES"

private theorem packet_sum4 {d m : ℕ} {O : Set E4} {f : Fin 4 → Field d} {K : ℝ}
    (h : ∀ i, Packet d O m (f i) K) :
    Packet d O m (fun w x => ∑ i, f i w x) (4 * K) := by
  have hg := packet_finset_sum Finset.univ f (fun _ => K) (fun i _ => h i)
  have hcount : (∑ _ : Fin 4, K) = 4 * K := by simp [nsmul_eq_mul]
  rw [hcount] at hg
  refine packet_values hg (fun w _ => Eventually.of_forall fun x => ?_)
  simp only [Finset.sum_apply]

private abbrev Terms {d : ℕ} (T : Color d →L[ℝ] Color d →L[ℝ] Color d)
    (Bφ : Fin 4 → E4 → End d) (Γ : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ)
    (a : Fin 4 → Field d) (u : Field d) (i j : Fin 4) : Field d :=
  bracket T (a i) (shift j u) + bracket T (a j) (shift i u) +
    bracket T (shift i (a j)) u + Mmul (Bφ i) (bracket T (a j) u) +
    bracket T (a i) (Mmul (Bφ j) u) + bracket T (a i) (bracket T (a j) u) -
    (fun w x => ∑ k : Fin 4, Mmul (smulM (Γ i j k)) (bracket T (a k) u) w x)

private abbrev Value {d : ℕ} (T : Color d →L[ℝ] Color d →L[ℝ] Color d)
    (ginv : Fin 4 → Fin 4 → E4 → ℝ) (Bφ : Fin 4 → E4 → End d)
    (Γ : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ) (a : Fin 4 → Field d) (u : Field d) :
    Field d :=
  fun w x => -(∑ i : Fin 4, ∑ j : Fin 4, Mmul (smulM (ginv i j)) (Terms T Bφ Γ a u i j) w x)

private abbrev totalMass {d : ℕ} {O : Set E4} (s : ℕ) (a : Fin 4 → Tower d O) : ℝ :=
  ∑ i, Mass s (a i)

private theorem mass_le_total {d : ℕ} {O : Set E4} (s : ℕ)
    (a : Fin 4 → Tower d O) (i : Fin 4) : Mass s (a i) ≤ totalMass s a :=
  Finset.single_le_sum (f := fun j : Fin 4 => Mass s (a j))
    (fun j _ => mass_nonneg s (a j)) (Finset.mem_univ i)

private theorem same_connection_assembly (d : ℕ) (U : Set E4) (x₀ : E4) (R r₁ r₂ : ℝ)
    (hU : IsOpen U) (hr₂ : 0 < r₂) (hr₂₁ : r₂ < r₁) (hr₁R : r₁ < R)
    (hcl : Metric.closedBall x₀ R ⊆ U ∩ OpenBox)
    (ginv : Fin 4 → Fin 4 → E4 → ℝ) (Bφ : Fin 4 → E4 → End d)
    (Γ : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (ginv i j) U)
    (hB : ∀ i, ContDiffOn ℝ ∞ (Bφ i) U)
    (hΓ : ∀ i j k, ContDiffOn ℝ ∞ (Γ i j k) U)
    (T : Color d →L[ℝ] Color d →L[ℝ] Color d) (s m : ℕ) (hs : 4 ≤ s) (hm : m + 1 ≤ s) :
    let O := Metric.ball x₀ R
    let V := Metric.ball x₀ r₂
    ∃ D > (0 : ℝ), ∀ (a : Fin 4 → Tower d O) (u : Tower d O),
      (∀ i, WeakJet d O s (a i)) → WeakJet d O (m + 1) u →
      Packet d V m (Value T ginv Bφ Γ (fun i => read (a i)) (read u))
        (D * (totalMass s a + (totalMass s a)^2) * Mass (m + 1) u) := by
  classical
  intro O V
  let I := Metric.ball x₀ r₁
  have h1 : 0 < r₁ := hr₂.trans hr₂₁
  have hR : 0 < R := h1.trans hr₁R
  have hr₂R : r₂ < R := hr₂₁.trans hr₁R
  have hm' : m < s := by omega
  have hcU : Metric.closedBall x₀ R ⊆ U := hcl.trans inter_subset_left
  have hcBox : Metric.closedBall x₀ R ⊆ OpenBox := hcl.trans inter_subset_right
  have hciU : Metric.closedBall x₀ r₁ ⊆ U :=
    (Metric.closedBall_subset_closedBall hr₁R.le).trans hcU
  have hciBox : Metric.closedBall x₀ r₁ ⊆ OpenBox :=
    (Metric.closedBall_subset_closedBall hr₁R.le).trans hcBox
  have hcvU : Metric.closedBall x₀ r₂ ⊆ U :=
    (Metric.closedBall_subset_closedBall hr₂R.le).trans hcU
  have hIO : I ⊆ O := Metric.ball_subset_ball hr₁R.le
  have hVI : V ⊆ I := Metric.ball_subset_ball hr₂₁.le
  obtain ⟨Dfirst,hDfirst,hFirst⟩ :=
    OriginalASDFirstOrderConnectionProductsHaveTheirActualOrderedSobolevJets.the_two_first_order_bilinear_connection_products_have_their_literal_measured_leibniz_jets
      d d d x₀ R r₂ hr₂ hr₂R hcBox s m hs hm
  obtain ⟨Cmid,hCmid,makeMid⟩ := bracket_rule d x₀ R r₁ h1 hr₁R hcBox U hU hcU T s m hs hm'
  obtain ⟨Csmall,hCsmall,makeSmall⟩ := bracket_rule d x₀ R r₂ hr₂ hr₂R hcBox U hU hcU T s m hs hm'
  obtain ⟨Cnested,hCnested,makeNested⟩ :=
    bracket_rule d x₀ r₁ r₂ hr₂ hr₂₁ hciBox U hU hciU T s m hs hm'
  choose bO hbO makeBO using fun i => smooth_rule d U x₀ R hU hR hcU (Bφ i) (hB i) m
  choose bV hbV makeBV using fun i => smooth_rule d U x₀ r₂ hU hr₂ hcvU (Bφ i) (hB i) m
  have hΓ' (i j k : Fin 4) : ContDiffOn ℝ ∞ (smulM (d := d) (Γ i j k)) U :=
    (hΓ i j k).smul contDiffOn_const
  have hg' (i j : Fin 4) : ContDiffOn ℝ ∞ (smulM (d := d) (ginv i j)) U :=
    (hg i j).smul contDiffOn_const
  choose cΓ hcΓ makeΓ using fun i j k =>
    smooth_rule d U x₀ r₂ hU hr₂ hcvU (smulM (Γ i j k)) (hΓ' i j k) m
  choose cg hcg makeg using fun i j =>
    smooth_rule d U x₀ r₂ hU hr₂ hcvU (smulM (ginv i j)) (hg' i j) m
  let Cfirst := Dfirst * (1 + ‖T‖)
  have hCfirst : 0 < Cfirst := mul_pos hDfirst (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg T))
  let K := 1 + Cfirst + Cmid + Csmall + Cnested + (∑ i, bO i) + (∑ i, bV i) +
    (∑ i, ∑ j, ∑ k, cΓ i j k) + (∑ i, ∑ j, cg i j)
  have hbOn : 0 ≤ ∑ i, bO i := Finset.sum_nonneg fun i _ => (hbO i).le
  have hbVn : 0 ≤ ∑ i, bV i := Finset.sum_nonneg fun i _ => (hbV i).le
  have hΓn : 0 ≤ ∑ i, ∑ j, ∑ k, cΓ i j k :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => (hcΓ i j k).le
  have hgn : 0 ≤ ∑ i, ∑ j, cg i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hcg i j).le
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hK : 0 < K := zero_lt_one.trans_le hK1
  have hFstK : Cfirst ≤ K := by dsimp [K]; linarith
  have hMidK : Cmid ≤ K := by dsimp [K]; linarith
  have hSmallK : Csmall ≤ K := by dsimp [K]; linarith
  have hNestK : Cnested ≤ K := by dsimp [K]; linarith
  have hbOK (i : Fin 4) : bO i ≤ K :=
    (Finset.single_le_sum (f := bO) (fun j _ => (hbO j).le) (Finset.mem_univ i)).trans
      (by dsimp [K]; linarith)
  have hbVK (i : Fin 4) : bV i ≤ K :=
    (Finset.single_le_sum (f := bV) (fun j _ => (hbV j).le) (Finset.mem_univ i)).trans
      (by dsimp [K]; linarith)
  have hΓK (i j k : Fin 4) : cΓ i j k ≤ K := by
    calc
      _ ≤ ∑ l, cΓ i j l := Finset.single_le_sum (fun l _ => (hcΓ i j l).le) (Finset.mem_univ k)
      _ ≤ ∑ j, ∑ l, cΓ i j l := Finset.single_le_sum
        (fun j _ => Finset.sum_nonneg fun l _ => (hcΓ i j l).le) (Finset.mem_univ j)
      _ ≤ ∑ i, ∑ j, ∑ l, cΓ i j l := Finset.single_le_sum
        (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => (hcΓ i j l).le)
        (Finset.mem_univ i)
      _ ≤ K := by dsimp [K]; linarith
  have hgK (i j : Fin 4) : cg i j ≤ K := by
    calc
      _ ≤ ∑ l, cg i l := Finset.single_le_sum (fun l _ => (hcg i l).le) (Finset.mem_univ j)
      _ ≤ ∑ i, ∑ l, cg i l := Finset.single_le_sum
        (fun i _ => Finset.sum_nonneg fun l _ => (hcg i l).le) (Finset.mem_univ i)
      _ ≤ K := by dsimp [K]; linarith
  let D := 160 * K^3
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro a u ha hu
  let α := totalMass s a
  let β := Mass (m + 1) u
  let af := fun i => read (a i)
  let uf := read u
  have hα : 0 ≤ α := Finset.sum_nonneg fun i _ => mass_nonneg s (a i)
  have hβ : 0 ≤ β := mass_nonneg _ u
  have hpA (i : Fin 4) : Packet d O s (af i) α :=
    packet_mono (packet_of_tower (a i) (ha i) le_rfl) (mass_le_total s a i)
  have hpAI (i : Fin 4) : Packet d I s (af i) α := packet_restrict hIO (hpA i)
  have hpU : Packet d O m uf β := packet_of_tower u hu (by omega)
  have hpBmid (j : Fin 4) : Packet d I m (bracket T (af j) uf) (K * α * β) :=
    packet_mono (makeMid (af j) uf α β (hpA j) hpU)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMidK hα) hβ)
  have hpBsmall (j : Fin 4) : Packet d V m (bracket T (af j) uf) (K * α * β) :=
    packet_restrict hVI (hpBmid j)
  have hpO (j : Fin 4) : Packet d O m (Mmul (Bφ j) uf) (K * β) :=
    packet_mono (makeBO j uf β hpU) (mul_le_mul_of_nonneg_right (hbOK j) hβ)
  choose Adu Dau hWeak hRead hBounds using fun i => hFirst T (a i) u (ha i) hu
  have hFirstBound (i j : Fin 4) (k : ℕ) (w : Fin k → Fin 4) (hw : k ≤ m) :
      ‖Adu i j (List.ofFn w)‖ + ‖Dau i j (List.ofFn w)‖ ≤ K * α * β := by
    calc
      _ ≤ Dfirst * ‖T‖ * Mass s (a i) * β := hBounds i j k w hw
      _ ≤ Cfirst * α * β := by
        have hT : ‖T‖ ≤ 1 + ‖T‖ := le_add_of_nonneg_left zero_le_one
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hT hDfirst.le) (mass_le_total s a i)
            (mass_nonneg s (a i)) hCfirst.le) hβ
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFstK hα) hβ
  have hpAdu (i j : Fin 4) : Packet d V m (bracket T (af i) (shift j uf)) (K * α * β) :=
    packet_from_fin_bound (Adu i j) (hWeak i j).1 (fun w hw => (hRead i j w hw).1)
      (fun k w hw => (le_add_of_nonneg_right (norm_nonneg (Dau i j (List.ofFn w)))).trans
        (hFirstBound i j k w hw))
  have hpDau (i j : Fin 4) : Packet d V m (bracket T (shift j (af i)) uf) (K * α * β) :=
    packet_from_fin_bound (Dau i j) (hWeak i j).2 (fun w hw => (hRead i j w hw).2)
      (fun k w hw => (le_add_of_nonneg_left (norm_nonneg (Adu i j (List.ofFn w)))).trans
        (hFirstBound i j k w hw))
  let L := K^2 * (α + α^2) * β
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hLin : K^2 * α * β ≤ L := by
    apply mul_le_mul_of_nonneg_right _ hβ
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg α)) (sq_nonneg K)
  have hQuad : K^2 * α^2 * β ≤ L := by
    apply mul_le_mul_of_nonneg_right _ hβ
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hα) (sq_nonneg K)
  have hKsq : K ≤ K^2 := by nlinarith [mul_nonneg hK.le (sub_nonneg.mpr hK1)]
  have hLfirst : K * α * β ≤ L :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKsq hα) hβ).trans hLin
  have hLouter : K * (K * α * β) ≤ L := by
    calc
      _ = K^2 * α * β := by ring
      _ ≤ L := hLin
  have hLinner : K * α * (K * β) ≤ L := by
    calc
      _ = K^2 * α * β := by ring
      _ ≤ L := hLin
  have hLdouble : K * α * (K * α * β) ≤ L := by
    calc
      _ = K^2 * α^2 * β := by ring
      _ ≤ L := hQuad
  have hEach (i j : Fin 4) : Packet d V m (Terms T Bφ Γ af uf i j) (10 * L) := by
    have p₁ := packet_mono (hpAdu i j) hLfirst
    have p₂ := packet_mono (hpAdu j i) hLfirst
    have p₃ := packet_mono (hpDau j i) hLfirst
    have p₄ : Packet d V m (Mmul (Bφ i) (bracket T (af j) uf)) L :=
      packet_mono (makeBV i _ _ (hpBsmall j))
        ((mul_le_mul_of_nonneg_right (hbVK i) (by positivity)).trans hLouter)
    have p₅ : Packet d V m (bracket T (af i) (Mmul (Bφ j) uf)) L :=
      packet_mono (makeSmall _ _ α (K * β) (hpA i) (hpO j))
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSmallK hα)
          (mul_nonneg hK.le hβ)).trans hLinner)
    have p₆ : Packet d V m (bracket T (af i) (bracket T (af j) uf)) L :=
      packet_mono (makeNested _ _ α (K * α * β) (hpAI i) (hpBmid j))
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNestK hα)
          (by positivity)).trans hLdouble)
    have pΓ (k : Fin 4) : Packet d V m (Mmul (smulM (Γ i j k)) (bracket T (af k) uf)) L :=
      packet_mono (makeΓ i j k _ _ (hpBsmall k))
        ((mul_le_mul_of_nonneg_right (hΓK i j k) (by positivity)).trans hLouter)
    have h := packet_sub (packet_add (packet_add (packet_add (packet_add (packet_add p₁ p₂) p₃) p₄) p₅) p₆)
      (packet_sum4 pΓ)
    have he : L + L + L + L + L + L + 4 * L = 10 * L := by ring
    exact he ▸ h
  have hOut (i j : Fin 4) :
      Packet d V m (Mmul (smulM (ginv i j)) (Terms T Bφ Γ af uf i j)) (K * (10 * L)) :=
    packet_mono (makeg i j _ _ (hEach i j))
      (mul_le_mul_of_nonneg_right (hgK i j) (mul_nonneg (by norm_num) hL))
  have hSum := packet_sum4 (fun i => packet_sum4 (fun j => hOut i j))
  have he : 4 * (4 * (K * (10 * L))) = D * (α + α^2) * β := by dsimp [D,L]; ring
  exact he ▸ packet_neg hSum

run_cmd recordBoundary "ALL_LITERAL_FIRST_ORDER_LOWER_AND_NESTED_BRACKET_TERMS"

theorem the_same_two_first_order_and_all_lower_connection_terms_have_their_ordered_weak_jets :
∀ d : ℕ,
  let E := EuclideanSpace ℝ (Fin 4);
  let F := fun r : ℕ => EuclideanSpace ℝ (Fin r);
  let vol := (volume : Measure E);
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let openBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
  let δ := fun (r : ℕ) (v : E → F r) (i : Fin 4) x => fderiv ℝ v x (dir i);
  let Test := fun (r : ℕ) (O : Set E) (v : E → F r) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
  let W := fun (r : ℕ) (O : Set E) (m : ℕ) (jets : List (Fin 4) → Lp (F r) 2 (vol.restrict O)) =>
    ∀ (word : List (Fin 4)) (i : Fin 4), word.length < m → ∀ v, Test r O v →
      (∫ x : E, inner ℝ (jets (i :: word) x) (v x) ∂(vol.restrict O)) =
        -(∫ x : E, inner ℝ (jets word x) (δ r v i x) ∂(vol.restrict O));
  let splits := fun (word : List (Fin 4)) =>
    word.foldr (fun i (s : List (List (Fin 4) × List (Fin 4))) =>
      (s.map fun p => (i :: p.1, p.2)) ++ (s.map fun p => (p.1, i :: p.2))) [([], [])];
  let A := F d;
  let End := A →L[ℝ] A;
  let Fields := List (Fin 4) → E → A;
  let dEnd := fun (i : Fin 4) (f : E → End) (x : E) => fderiv ℝ f x (dir i);
  let iter := fun (word : List (Fin 4)) (f : E → End) => word.foldr dEnd f;
  let Mmul := fun (M : E → End) (f : Fields) (word : List (Fin 4)) (x : E) =>
    ((splits word).map (fun p => iter p.1 M x (f p.2 x))).sum;
  let shift := fun (i : Fin 4) (f : Fields) (word : List (Fin 4)) => f (word ++ [i]);
  let smulM := fun (c : E → ℝ) (x : E) => c x • ContinuousLinearMap.id ℝ A;
  let mass := fun (O : Set E) (n : ℕ) (jets : List (Fin 4) → Lp A 2 (vol.restrict O)) =>
    ∑ j : Fin (n + 1), ∑ a : Fin j.val → Fin 4, ‖jets (List.ofFn a)‖;
  ∀ (U : Set E) (x₀ : E) (R r₁ r₂ : ℝ),
    IsOpen U → 0 < r₂ → r₂ < r₁ → r₁ < R → Metric.closedBall x₀ R ⊆ U ∩ openBox →
    let outer := Metric.ball x₀ R;
    let innerBall := Metric.ball x₀ r₂;
    let μ := vol.restrict outer;
    let μsmall := vol.restrict innerBall;
    ∀ (ginv : Fin 4 → Fin 4 → E → ℝ) (Bφ : Fin 4 → E → End) (Γ : Fin 4 → Fin 4 → Fin 4 → E → ℝ),
      (∀ i j, ContDiffOn ℝ ∞ (ginv i j) U) →
      (∀ i, ContDiffOn ℝ ∞ (Bφ i) U) →
      (∀ i j k, ContDiffOn ℝ ∞ (Γ i j k) U) →
    ∀ (T : A →L[ℝ] A →L[ℝ] A),
      let bracket := fun (f h : Fields) (word : List (Fin 4)) (x : E) =>
        ((splits word).map (fun p => T (f p.1 x) (h p.2 x))).sum;
      ∀ (s m : ℕ), 4 ≤ s → m + 1 ≤ s →
        ∃ D > (0 : ℝ), ∀ (a : Fin 4 → List (Fin 4) → Lp A 2 μ)
          (u : List (Fin 4) → Lp A 2 μ),
          (∀ i, W d outer s (a i)) → W d outer (m + 1) u →
          let af := fun (i : Fin 4) (word : List (Fin 4)) (x : E) => a i word x;
          let uf := fun (word : List (Fin 4)) (x : E) => u word x;
          let terms := fun (i j : Fin 4) (word : List (Fin 4)) (x : E) =>
            bracket (af i) (shift j uf) word x + bracket (af j) (shift i uf) word x +
            bracket (shift i (af j)) uf word x +
            Mmul (Bφ i) (bracket (af j) uf) word x +
            bracket (af i) (Mmul (Bφ j) uf) word x +
            bracket (af i) (bracket (af j) uf) word x -
            ∑ k : Fin 4, Mmul (smulM (Γ i j k)) (bracket (af k) uf) word x;
          let val := fun (word : List (Fin 4)) (x : E) =>
            -(∑ i : Fin 4, ∑ j : Fin 4, Mmul (smulM (ginv i j)) (terms i j) word x);
          ∃ out : List (Fin 4) → Lp A 2 μsmall,
            W d innerBall m out ∧
            (∀ word, word.length ≤ m → (fun x : E => out word x) =ᵐ[μsmall] val word) ∧
            ∀ (k : ℕ) (i : Fin k → Fin 4), k ≤ m →
              let massA := ∑ j : Fin 4, mass outer s (a j);
              ‖out (List.ofFn i)‖ ≤ D * (massA + massA^2) * mass outer (m + 1) u
:= by
  intro d E F vol dir openBox δ Test₀ W₀ splits A End₀ Fields dEnd iter Mmul₀ shift₀ smulM₀ mass
    U x₀ R r₁ r₂ hU hr₂ hr₂₁ hr₁R hcl outer innerBall μ μsmall
    ginv Bφ Γ hg hB hΓ T bracket₀ s m hs hm
  obtain ⟨D,hD,h⟩ :=
    same_connection_assembly d U x₀ R r₁ r₂ hU hr₂ hr₂₁ hr₁R hcl
      ginv Bφ Γ hg hB hΓ T s m hs hm
  refine ⟨D,hD,?_⟩
  intro a u ha hu
  obtain ⟨out,hW,hData⟩ := h a u ha hu
  exact ⟨out,hW,fun w hw => (hData w hw).1,
    fun k i hk => (hData (List.ofFn i) (by simpa only [List.length_ofFn] using hk)).2⟩

run_cmd recordBoundary "LITERAL_AGY58_SIGNS_AND_ACTUAL_ORDERED_JETS"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDWeightedConnectionDifferenceHasAllItsActualWeakProductJets
