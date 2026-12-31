import KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicReciprocalWeakEquationSuppliesItsFirstMeasuredJets
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph
import KnotHolonomy.ProofExecution20261113.OriginalASDSameLocalizedWeakSourceEntersThePeriodicStrongGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDSamePeriodicRealScalarJetsHaveSmoothPhysicalFourierCores
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 24000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDTwoNestedPeriodicCutoffsRegularizeTheSameReciprocalDistribution

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1365:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5a0c220423fa_B1365_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev Phys := EuclideanSpace ℝ (Fin 4)
private abbrev Mode := Fin 4 → ℤ
private abbrev Color (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev Torus := UnitAddTorus (Fin 4)
private abbrev haar := (volume : Measure Torus)
private abbrev HL (r : ℕ) := Lp (Color r) 2 haar
private abbrev Event (r : ℕ) := HL r →L[ℝ] HL r
private abbrev EndColor (r : ℕ) := Color r →L[ℝ] Color r
private abbrev dir (i : Fin 4) : Phys := EuclideanSpace.single i 1
private abbrev lattice (k : Mode) : Phys := WithLp.toLp 2 (fun i => (2 * Real.pi) * (k i : ℝ))
private abbrev physicalRead (z : Torus) : Phys :=
  WithLp.toLp 2 ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val)
private abbrev jet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (v : Phys → F) (x : Phys) := fderiv ℝ v x (dir i)
private abbrev SmoothPeriodic {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : Phys → F) := ContDiff ℝ ∞ v ∧ ∀ n x, v (x+lattice n) = v x
private abbrev pair {r : ℕ} (u : HL r) (v : Phys → Color r) : ℝ :=
  ∫ z : Torus, inner ℝ (u z) (v (physicalRead z)) ∂haar

open Lean Elab Term in
elab "pinned1365% " mod:ident nm:ident : term => do
  let moduleName := Name.str (Name.str (Name.str .anonymous "KnotHolonomy") "ProofExecution20261113")
    (mod.getId.toString)
  let name := mkPrivateNameCore moduleName (moduleName ++ nm.getId)
  let info ← getConstInfo name
  return mkConst name (info.levelParams.map fun _ => .zero)

private theorem jet_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : Phys → F} (hv : SmoothPeriodic v) (i : Fin 4) : SmoothPeriodic (jet i v) :=
  (pinned1365% OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart SmoothPeriodic.partialD) hv i

private theorem jet_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : Phys → ℝ} {v : Phys → F} (ha : ContDiff ℝ ∞ a) (hv : ContDiff ℝ ∞ v)
    (i : Fin 4) (x : Phys) :
    jet i (fun y => a y • v y) x = a x • jet i v x + jet i a x • v x :=
  (pinned1365% OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart partialD_smul) ha hv i x

private theorem smooth_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : Phys → ℝ} {v : Phys → F} (ha : SmoothPeriodic a) (hv : SmoothPeriodic v) :
    SmoothPeriodic (fun x => a x • v x) :=
  ⟨ha.1.smul hv.1,fun k x => by simp only [ha.2,hv.2]⟩

private abbrev principal (a : Fin 4 → Fin 4 → Phys → ℝ) (i j : Fin 4) (x : Phys) :=
  a i j x - (if i = j then 1 else 0)
private abbrev cutoff₀ {r : ℕ} (a : Fin 4 → Fin 4 → Phys → ℝ)
    (b : Fin 4 → Phys → EndColor r) (χ : Phys → ℝ) (x : Phys) : EndColor r :=
  ((∑ i : Fin 4, ∑ j : Fin 4, principal a i j x * jet i (jet j χ) x) •
    ContinuousLinearMap.id ℝ (Color r)) + ∑ i : Fin 4, (jet i χ x) • b i x
private abbrev cutoff₁ (a : Fin 4 → Fin 4 → Phys → ℝ) (χ : Phys → ℝ) (j : Fin 4) (x : Phys) :=
  ∑ i : Fin 4, (principal a i j x + principal a j i x) * jet i χ x
private abbrev physicalOp {r : ℕ} (a : Fin 4 → Fin 4 → Phys → ℝ)
    (b : Fin 4 → Phys → EndColor r) (c : Phys → EndColor r)
    (v : Phys → Color r) (x : Phys) : Color r :=
  -(∑ i : Fin 4, jet i (jet i v) x) +
    (∑ i : Fin 4, ∑ j : Fin 4, a i j x • jet i (jet j v) x) +
    (∑ i : Fin 4, b i x (jet i v x)) + c x (v x)

private theorem principal_smooth {a : Fin 4 → Fin 4 → Phys → ℝ}
    (ha : ∀ i j, SmoothPeriodic (a i j)) (i j : Fin 4) : SmoothPeriodic (principal a i j) :=
  (pinned1365% OriginalASDScalarPhysicalWeakCutoffHasItsActualFirstJetCommutator principalPart_smooth_periodic)
    ha i j

private theorem cutoff₁_smooth {a : Fin 4 → Fin 4 → Phys → ℝ} {χ : Phys → ℝ}
    (ha : ∀ i j, SmoothPeriodic (a i j)) (hχ : SmoothPeriodic χ) (j : Fin 4) :
    SmoothPeriodic (cutoff₁ a χ j) :=
  (pinned1365% OriginalASDScalarPhysicalWeakCutoffHasItsActualFirstJetCommutator cutoffFirst_smooth_periodic)
    (principal_smooth ha) hχ j

private theorem cutoff₀_continuous {r : ℕ} {a : Fin 4 → Fin 4 → Phys → ℝ}
    {b : Fin 4 → Phys → EndColor r} {χ : Phys → ℝ}
    (ha : ∀ i j, SmoothPeriodic (a i j)) (hb : ∀ i, SmoothPeriodic (b i)) (hχ : SmoothPeriodic χ) :
    Continuous (cutoff₀ a b χ) :=
  (pinned1365% OriginalASDScalarPhysicalWeakCutoffHasItsActualFirstJetCommutator cutoffZero_continuous)
    (principal_smooth ha) hb hχ

private theorem physical_continuous {r : ℕ} {a : Fin 4 → Fin 4 → Phys → ℝ}
    {b : Fin 4 → Phys → EndColor r} {c : Phys → EndColor r} {v : Phys → Color r}
    (ha : ∀ i j, SmoothPeriodic (a i j)) (hb : ∀ i, Continuous (b i)) (hc : Continuous c)
    (hv : SmoothPeriodic v) : Continuous (physicalOp a b c v) := by
  have h :=
    (pinned1365% OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart bodyOperator_continuous)
      (0 : ℝ) (fun i j => (ha i j).1.continuous) hb hc hv.1
  change Continuous (fun x => physicalOp a b c v x + (0 : ℝ) • v x) at h
  simpa only [zero_smul,add_zero] using h

private theorem physical_product {r : ℕ} (a : Fin 4 → Fin 4 → Phys → ℝ)
    (b : Fin 4 → Phys → EndColor r) (c : Phys → EndColor r) (χ : Phys → ℝ)
    (v : Phys → Color r) (hχ : ContDiff ℝ ∞ χ) (hv : ContDiff ℝ ∞ v) (x : Phys) :
    physicalOp a b c (fun y => χ y • v y) x =
      χ x • physicalOp a b c v x +
        (∑ j : Fin 4, cutoff₁ a χ j x • jet j v x) + cutoff₀ a b χ x (v x) := by
  let χv := fun y => χ y • v y
  have hMain (w : Phys → Color r) :
      (∑ i : Fin 4, ∑ j : Fin 4, principal a i j x • jet i (jet j w) x) =
        -(∑ i : Fin 4, jet i (jet i w) x) +
          ∑ i : Fin 4, ∑ j : Fin 4, a i j x • jet i (jet j w) x :=
    (pinned1365% OriginalASDSameLocalizedWeakSourceEntersThePeriodicStrongGraph diagonal_contraction)
      (fun i j => a i j x) (fun i j => jet i (jet j w) x)
  have hUpper :
      (∑ i : Fin 4, ∑ j : Fin 4, principal a i j x • jet i (jet j χv) x) =
        χ x • (∑ i : Fin 4, ∑ j : Fin 4, principal a i j x • jet i (jet j v) x) +
          (∑ j : Fin 4, cutoff₁ a χ j x • jet j v x) +
          (∑ i : Fin 4, ∑ j : Fin 4, principal a i j x * jet i (jet j χ) x) • v x :=
    (pinned1365% OriginalASDScalarPhysicalWeakCutoffHasItsActualFirstJetCommutator cutoff_principal_product)
      (principal a) hχ hv x
  rw [hMain χv,hMain v] at hUpper
  change physicalOp a b c χv x = _
  unfold physicalOp
  rw [hUpper]
  simp only [χv,jet_smul hχ hv,map_smul,map_add,Finset.sum_add_distrib,← Finset.smul_sum,
    smul_add,add_apply,smul_apply,sum_apply,ContinuousLinearMap.id_apply]
  abel

private theorem cutoff_values_zero {r : ℕ} (a : Fin 4 → Fin 4 → Phys → ℝ)
    (b : Fin 4 → Phys → EndColor r) (χ : Phys → ℝ) {x : Phys} (hx : x ∉ tsupport χ) :
    cutoff₀ a b χ x = 0 ∧ ∀ j, cutoff₁ a χ j x = 0 := by
  have hd (i : Fin 4) : jet i χ x = 0 := by
    unfold jet
    rw [fderiv_of_notMem_tsupport ℝ hx,zero_apply]
  have hdd (i j : Fin 4) : jet i (jet j χ) x = 0 := by
    unfold jet
    rw [fderiv_of_notMem_tsupport ℝ (fun hz => hx (tsupport_fderiv_apply_subset ℝ (dir j) hz)),
      zero_apply]
  refine ⟨?_,fun j => by simp [cutoff₁,hd]⟩
  apply ContinuousLinearMap.ext
  intro z
  simp only [cutoff₀,add_apply,smul_apply,sum_apply,hd,hdd,mul_zero,Finset.sum_const_zero,
    zero_smul,add_zero,zero_apply]

private theorem read_smul {r : ℕ} (u v : HL r) (a : Phys → ℝ)
    (w : Phys → Color r) (h : (fun z => v z) =ᵐ[haar] fun z => a (physicalRead z) • u z) :
    pair v w = pair u (fun x => a x • w x) :=
  (pinned1365% OriginalASDScalarPhysicalWeakCutoffHasItsActualFirstJetCommutator weakPair_scalar_read) u v a w h

private theorem read_map_adjoint {r : ℕ} (u v : HL r) (a : Phys → EndColor r)
    (w : Phys → Color r) (h : (fun z => v z) =ᵐ[haar] fun z => (a (physicalRead z)).adjoint (u z)) :
    pair v w = pair u (fun x => a x (w x)) := by
  unfold pair
  apply integral_congr_ae
  filter_upwards [h] with z hz
  rw [hz,ContinuousLinearMap.adjoint_inner_left]

private theorem read_inner {r : ℕ} (u v : HL r) (w : Phys → Color r)
    (h : (fun z => v z) =ᵐ[haar] fun z => w (physicalRead z)) :
    inner ℝ u v = pair u w :=
  (pinned1365% OriginalASDSameLocalizedWeakSourceEntersThePeriodicStrongGraph haar_inner_read)
    haar u v _ h

private theorem read_mem {r : ℕ} (v : Phys → Color r) (hv : Continuous v) :
    MemLp (fun z => v (physicalRead z)) 2 haar :=
  (pinned1365% OriginalASDScalarPhysicalWeakCutoffHasItsActualFirstJetCommutator physical_test_memLp) v hv

private theorem scalar_multiplier (r : ℕ) (q : Phys → ℝ) (hq : Continuous q) :
    ∃ M : Event r, ∀ (g : HL r), (fun z => M g z) =ᵐ[haar] fun z => q (physicalRead z) • g z :=
  (pinned1365% OriginalASDScalarPhysicalWeakCutoffHasItsActualFirstJetCommutator exists_scalar_cutoff_multiplier) r q hq

private theorem adjoint_multiplier {r : ℕ} (q : Phys → EndColor r) (hq : Continuous q) :
    ∃ M : Event r, ∀ (g : HL r), (fun z => M g z) =ᵐ[haar] fun z => (q (physicalRead z)).adjoint (g z) := by
  let qa := fun x => (q x).adjoint
  have hqa : Continuous qa := ContinuousLinearMap.adjoint.toLinearIsometry.continuous.comp hq
  exact ⟨(pinned1365% OriginalASDScalarPhysicalWeakCutoffHasItsActualFirstJetCommutator coefficientMultiplier)
      qa hqa,
    fun g => (pinned1365% OriginalASDScalarPhysicalWeakCutoffHasItsActualFirstJetCommutator coefficientMultiplier_value)
      qa hqa g⟩

private theorem pair_sub {r : ℕ} (u v : HL r) (w : Phys → Color r) (hw : Continuous w) :
    pair (u-v) w = pair u w - pair v w := by
  let m := read_mem w hw
  rw [← read_inner (u-v) (m.toLp _) w m.coeFn_toLp,← read_inner u (m.toLp _) w m.coeFn_toLp,
    ← read_inner v (m.toLp _) w m.coeFn_toLp,inner_sub_left]

private theorem pair_add {r : ℕ} (u v : HL r) (w : Phys → Color r) (hw : Continuous w) :
    pair (u+v) w = pair u w + pair v w :=
  (pinned1365% OriginalASDScalarPhysicalWeakCutoffHasItsActualFirstJetCommutator weakPair_add_source) u v hw

private theorem pair_sum {r : ℕ} (u : Fin 4 → HL r) (w : Phys → Color r) (hw : Continuous w) :
    pair (∑ j, u j) w = ∑ j, pair (u j) w :=
  (pinned1365% OriginalASDScalarPhysicalWeakCutoffHasItsActualFirstJetCommutator weakPair_sum_source) u hw

private theorem pair_neg {r : ℕ} (u : HL r) (w : Phys → Color r) (hw : Continuous w) :
    pair (-u) w = -pair u w := by
  let m := read_mem w hw
  rw [← read_inner (-u) (m.toLp _) w m.coeFn_toLp,← read_inner u (m.toLp _) w m.coeFn_toLp,
    inner_neg_left]

private theorem pair_add_test {r : ℕ} (u : HL r) {v w : Phys → Color r}
    (hv : Continuous v) (hw : Continuous w) :
    pair u (fun x => v x+w x) = pair u v + pair u w :=
  (pinned1365% OriginalASDScalarPhysicalWeakCutoffHasItsActualFirstJetCommutator weakPair_add_test) u hv hw

private theorem pair_sum_test {r : ℕ} (u : HL r) {v : Fin 4 → Phys → Color r}
    (hv : ∀ i, Continuous (v i)) : pair u (fun x => ∑ j : Fin 4, v j x) = ∑ j, pair u (v j) :=
  (pinned1365% OriginalASDScalarPhysicalWeakCutoffHasItsActualFirstJetCommutator weakPair_sum_test) u hv

private theorem cutoff_reciprocal {r : ℕ}
    (a : Fin 4 → Fin 4 → Phys → ℝ) (b : Fin 4 → Phys → EndColor r) (c : Phys → EndColor r)
    (ha : ∀ i j, SmoothPeriodic (a i j)) (hb : ∀ i, SmoothPeriodic (b i)) (hc : Continuous c)
    (W : Set Phys) (χ : Phys → ℝ) (hχ : SmoothPeriodic χ) (hSupp : tsupport χ ⊆ W)
    (u g ub : HL r)
    (hLocal : ∀ v, SmoothPeriodic v → tsupport v ⊆ W → pair u (physicalOp a b c v) = pair g v)
    (hAgree : ∀ᵐ z ∂haar, physicalRead z ∈ tsupport χ → u z = ub z) :
    ∃ (M K₀ : Event r) (K₁ : Fin 4 → Event r),
      (∀ f : HL r, (fun z => M f z) =ᵐ[haar] fun z => χ (physicalRead z) • f z) ∧
      (∀ f : HL r, (fun z => K₀ f z) =ᵐ[haar] fun z => (cutoff₀ a b χ (physicalRead z)).adjoint (f z)) ∧
      (∀ j (f : HL r), (fun z => K₁ j f z) =ᵐ[haar] fun z => cutoff₁ a χ j (physicalRead z) • f z) ∧
      ∀ v, SmoothPeriodic v →
        pair (M u) (physicalOp a b c v) =
          pair (M g - K₀ ub) v + ∑ j : Fin 4, pair (-(K₁ j ub)) (jet j v) := by
  obtain ⟨M,hM⟩ := scalar_multiplier r χ hχ.1.continuous
  obtain ⟨K₀,hK₀⟩ := adjoint_multiplier (cutoff₀ a b χ) (cutoff₀_continuous ha hb hχ)
  choose K₁ hK₁ using fun j => scalar_multiplier r (cutoff₁ a χ j) (cutoff₁_smooth ha hχ j).1.continuous
  refine ⟨M,K₀,K₁,hM,hK₀,hK₁,?_⟩
  intro v hv
  have hφ := smooth_smul hχ hv
  have hφs : tsupport (fun x => χ x • v x) ⊆ W :=
    ((pinned1365% OriginalASDScalarPhysicalWeakCutoffHasItsActualFirstJetCommutator scalar_smul_support)
      χ v).trans hSupp
  have ht := hLocal (fun x => χ x • v x) hφ hφs
  have hP : Continuous (fun x => χ x • physicalOp a b c v x) :=
    hχ.1.continuous.smul (physical_continuous ha (fun i => (hb i).1.continuous) hc hv)
  have hFirst (j : Fin 4) : Continuous (fun x => cutoff₁ a χ j x • jet j v x) :=
    (cutoff₁_smooth ha hχ j).1.continuous.smul (jet_smooth hv j).1.continuous
  have hZero : Continuous (fun x => cutoff₀ a b χ x (v x)) :=
    (cutoff₀_continuous ha hb hχ).clm_apply hv.1.continuous
  have hSummed : Continuous (fun x => ∑ j : Fin 4, cutoff₁ a χ j x • jet j v x) :=
    continuous_finsetSum _ fun j _ => hFirst j
  have hPrincipalAndFirst : Continuous (fun x => χ x • physicalOp a b c v x
      + ∑ j : Fin 4, cutoff₁ a χ j x • jet j v x) := hP.add hSummed
  have hAt₀ : (fun z => K₀ ub z) =ᵐ[haar] fun z => (cutoff₀ a b χ (physicalRead z)).adjoint (u z) := by
    filter_upwards [hK₀ ub,hAgree] with z hz hEq
    rw [hz]
    by_cases hh : physicalRead z ∈ tsupport χ
    · rw [hEq hh]
    · rw [(cutoff_values_zero a b χ hh).1]
      simp
  have hAt₁ (j : Fin 4) :
      (fun z => K₁ j ub z) =ᵐ[haar] fun z => cutoff₁ a χ j (physicalRead z) • u z := by
    filter_upwards [hK₁ j ub,hAgree] with z hz hEq
    rw [hz]
    by_cases hh : physicalRead z ∈ tsupport χ
    · rw [hEq hh]
    · rw [(cutoff_values_zero a b χ hh).2 j]
      simp
  have hProduct := funext (physical_product a b c χ v hχ.1 hv.1)
  rw [hProduct,pair_add_test u hPrincipalAndFirst hZero,
    pair_add_test u hP hSummed,pair_sum_test u hFirst,
    ← read_smul u (M u) χ (physicalOp a b c v) (hM u), ← read_smul g (M g) χ v (hM g),
    ← read_map_adjoint u (K₀ ub) (cutoff₀ a b χ) v hAt₀] at ht
  have hMoved (j : Fin 4) := read_smul u (K₁ j ub) (cutoff₁ a χ j) (jet j v) (hAt₁ j)
  simp_rw [← hMoved] at ht
  rw [pair_sub _ _ _ hv.1.continuous]
  simp_rw [fun j : Fin 4 => pair_neg (K₁ j ub) (jet j v) (jet_smooth hv j).1.continuous,
    Finset.sum_neg_distrib]
  linarith only [ht]

run_cmd recordBoundary "TWO_CUTOFFS_USE_THE_SAME_SIGNED_PRIMAL_PRODUCT"


private abbrev ScalarLp := Lp ℂ 2 haar
private abbrev FB : HilbertBasis Mode ℂ ScalarLp := UnitAddTorus.mFourierBasis
private abbrev frequency (i : Fin 4) (k : Mode) : ℂ := Complex.I * (k i : ℂ)
private abbrev q (k : Mode) : ℝ := 1 + ∑ i : Fin 4, (k i : ℝ)^2

private abbrev physicalCoord {r : ℕ} (s : Fin r) : Color r →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) s)

private abbrev physicalCoeff {r : ℕ} (s : Fin r) : HL r →L[ℝ] ScalarLp :=
  (physicalCoord s).compLpL 2 haar

private def readCoeff {r : ℕ} (s : Fin r) (k : Mode) : HL r →L[ℝ] ℂ :=
  ((innerSL ℂ (FB k : ScalarLp)).restrictScalars ℝ).comp (physicalCoeff s)

private theorem read_represented {r : ℕ} (s : Fin r) (k : Mode) (a : HL r) :
    readCoeff s k a = FB.repr (physicalCoeff s a) k :=
  (FB.repr_apply_apply (physicalCoeff s a) k).symm

private theorem read_physical {r : ℕ} (a : HL r) (g : Phys → Color r)
    (h : ∀ᵐ z ∂haar, a z = g (physicalRead z)) (s : Fin r) (k : Mode) :
    readCoeff s k a = UnitAddTorus.mFourierCoeff ((physicalCoord s ∘ g) ∘ physicalRead) k := by
  rw [read_represented, UnitAddTorus.mFourierBasis_repr]
  unfold UnitAddTorus.mFourierCoeff
  apply integral_congr_ae
  filter_upwards [h, (physicalCoord s).coeFn_compLpL a] with z hz hcz
  rw [hcz, hz]
  rfl

private theorem periodic_fourier_derivative (g : Phys → ℂ) (hg : ContDiff ℝ ∞ g)
    (hper : ∀ n x, g (x + lattice n) = g x) (i : Fin 4) (k : Mode) :
    UnitAddTorus.mFourierCoeff ((fun x => fderiv ℝ g x (dir i)) ∘ physicalRead) k =
      frequency i k * UnitAddTorus.mFourierCoeff (g ∘ physicalRead) k := by
  exact (pinned1365% OriginalASDBodyChartParametrix smooth_periodic_fourier_derivative) g hg (fun n x => by
    change g (x + lattice n) = g x
    exact hper n x) i k

private theorem read_direction {r : ℕ} (g : Phys → Color r) (hg : ContDiff ℝ ∞ g)
    (hper : ∀ n x, g (x + lattice n) = g x) (i : Fin 4) (a b : HL r)
    (ha : ∀ᵐ z ∂haar, a z = g (physicalRead z))
    (hb : ∀ᵐ z ∂haar, b z = fderiv ℝ g (physicalRead z) (dir i))
    (s : Fin r) (k : Mode) : readCoeff s k b = frequency i k * readCoeff s k a := by
  rw [read_physical a g ha, read_physical b (fun x => fderiv ℝ g x (dir i)) hb]
  have h := periodic_fourier_derivative (physicalCoord s ∘ g)
    ((physicalCoord s).contDiff.comp hg) (by intro n x; simp only [Function.comp_apply, hper]) i k
  have hchain (x : Phys) :
      fderiv ℝ (fun y => physicalCoord s (g y)) x (dir i) =
        physicalCoord s (fderiv ℝ g x (dir i)) := by
    have hd := (physicalCoord s).hasFDerivAt.comp x (hg.differentiable (by simp) x).hasFDerivAt
    change fderiv ℝ (physicalCoord s ∘ g) x (dir i) = _
    rw [hd.fderiv]
    rfl
  simpa only [Function.comp_def, hchain] using h

private theorem q_ne_zero (k : Mode) : (q k : ℂ) ≠ 0 := by
  have hp : 0 < q k := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact_mod_cast hp.ne'

private theorem mode_weight (k : Mode) :
    1 - ∑ i : Fin 4, frequency i k * frequency i k = (q k : ℂ) := by
  have hf (i : Fin 4) :
      frequency i k * frequency i k = -((k i : ℂ) ^ 2) := by
    change (Complex.I * (k i : ℂ)) * (Complex.I * (k i : ℂ)) = _
    calc
      _ = Complex.I ^ 2 * (k i : ℂ) ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq, neg_one_mul]
  simp only [hf, Finset.sum_neg_distrib, sub_neg_eq_add]
  push_cast
  rfl

private theorem smooth_periodic_is_graph {r : ℕ}
    (J : Event r) (D : Fin 4 → Event r)
    (hJ : ∀ f s k, readCoeff s k (J f) = (q k : ℂ)⁻¹ * readCoeff s k f)
    (hD : ∀ f s i k, readCoeff s k (D i f) = frequency i k * readCoeff s k (J f))
    (v : Phys → Color r) (hv : SmoothPeriodic v) :
    ∃ f : HL r,
      ((fun z => J f z) =ᵐ[haar] fun z => v (physicalRead z)) ∧
      ∀ i, (fun z => D i f z) =ᵐ[haar] fun z => jet i v (physicalRead z) := by
  let m := read_mem v hv.1.continuous
  let mi (i : Fin 4) := read_mem (jet i v) (jet_smooth hv i).1.continuous
  let mii (i : Fin 4) := read_mem (jet i (jet i v)) (jet_smooth (jet_smooth hv i) i).1.continuous
  let V : HL r := m.toLp _
  let V₁ (i : Fin 4) : HL r := (mi i).toLp _
  let V₂ (i : Fin 4) : HL r := (mii i).toLp _
  let f := V - ∑ i, V₂ i
  have hV : (fun z => V z) =ᵐ[haar] fun z => v (physicalRead z) := m.coeFn_toLp
  have hV₁ (i : Fin 4) : (fun z => V₁ i z) =ᵐ[haar] fun z => jet i v (physicalRead z) := (mi i).coeFn_toLp
  have hV₂ (i : Fin 4) : (fun z => V₂ i z) =ᵐ[haar] fun z => jet i (jet i v) (physicalRead z) :=
    (mii i).coeFn_toLp
  have hFirst (i : Fin 4) (s : Fin r) (k : Mode) :
      readCoeff s k (V₁ i) = frequency i k * readCoeff s k V :=
    read_direction v hv.1 hv.2 i V (V₁ i) hV (hV₁ i) s k
  have hSecond (i : Fin 4) (s : Fin r) (k : Mode) :
      readCoeff s k (V₂ i) = frequency i k * frequency i k * readCoeff s k V := by
    calc
      _ = frequency i k * readCoeff s k (V₁ i) :=
        read_direction (jet i v) (jet_smooth hv i).1 (jet_smooth hv i).2 i
          (V₁ i) (V₂ i) (hV₁ i) (hV₂ i) s k
      _ = frequency i k * (frequency i k * readCoeff s k V) := congrArg (frequency i k * ·) (hFirst i s k)
      _ = _ := (mul_assoc _ _ _).symm
  have hLap (s : Fin r) (k : Mode) : readCoeff s k f =
      (q k : ℂ) * readCoeff s k V := by
    simp only [f,map_sub,map_sum,hSecond,← Finset.sum_mul,← mode_weight,sub_mul,one_mul]
  have hEq : J f = V := by
    apply (pinned1365% OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph modal_ext)
    intro s k
    change FB.repr (physicalCoeff s (J f)) k = FB.repr (physicalCoeff s V) k
    rw [← read_represented,← read_represented,hJ,hLap,inv_mul_cancel_left₀ (q_ne_zero k)]
  refine ⟨f,by simpa only [hEq] using hV,fun i => ?_⟩
  have hEqD : D i f = V₁ i := by
    apply (pinned1365% OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph modal_ext)
    intro s k
    change FB.repr (physicalCoeff s (D i f)) k = FB.repr (physicalCoeff s (V₁ i)) k
    rw [← read_represented,← read_represented,hD,hEq,hFirst]
  simpa only [hEqD] using hV₁ i

run_cmd recordBoundary "EVERY_ACTUAL_SMOOTH_PERIODIC_TEST_HAS_THE_SAME_GRAPH_JETS"

private abbrev combine {r : ℕ} (Au : Fin 4 → Fin 4 → Event r)
    (B : Fin 4 → Event r) (C : Event r)
    (u : HL r) (d : Fin 4 → HL r) (t : Fin 4 → Fin 4 → HL r) : HL r :=
  -(∑ i, t i i) + (∑ i, ∑ j, Au i j (t i j)) + (∑ i, B i (d i)) + C u

private abbrev normOp {r : ℕ} (J : Event r) (D : Fin 4 → Event r)
    (T : Fin 4 → Fin 4 → Event r) (Au : Fin 4 → Fin 4 → Event r)
    (B : Fin 4 → Event r) (C : Event r) : Event r :=
  -(∑ i, T i i) + (∑ i, ∑ j, (Au i j).comp (T i j)) + (∑ i, (B i).comp (D i)) + C.comp J

private theorem normOp_apply {r : ℕ} (J : Event r) (D : Fin 4 → Event r)
    (T : Fin 4 → Fin 4 → Event r) (Au : Fin 4 → Fin 4 → Event r)
    (B : Fin 4 → Event r) (C : Event r) (f : HL r) :
    normOp J D T Au B C f =
      combine Au B C (J f) (fun i => D i f) (fun i j => T i j f) := by
  simp only [normOp,combine,add_apply,neg_apply,sum_apply,ContinuousLinearMap.comp_apply]

set_option linter.unusedTactic false in
private theorem weak_full_graph {r : ℕ}
    (J : Event r) (D : Fin 4 → Event r) (T : Fin 4 → Fin 4 → Event r)
    (hJ : ∀ f s k, readCoeff s k (J f) = (q k : ℂ)⁻¹ * readCoeff s k f)
    (hD : ∀ f s i k, readCoeff s k (D i f) = frequency i k * readCoeff s k (J f))
    (hT : ∀ f s i j k, readCoeff s k (T i j f) = frequency i k * frequency j k * readCoeff s k (J f))
    (a : Fin 4 → Fin 4 → Phys → ℝ) (b : Fin 4 → Phys → EndColor r) (c : Phys → EndColor r)
    (Au : Fin 4 → Fin 4 → Event r) (B : Fin 4 → Event r) (C : Event r)
    (hA : ∀ f i j, ∀ᵐ z ∂haar, Au i j f z = a i j (physicalRead z) • f z)
    (hB : ∀ f i, ∀ᵐ z ∂haar, B i f z = b i (physicalRead z) (f z))
    (hC : ∀ f, ∀ᵐ z ∂haar, C f z = c (physicalRead z) (f z))
    (u g : HL r) (du : Fin 4 → HL r)
    (hWeak : ∀ v, SmoothPeriodic v →
      pair u (physicalOp a b c v) = pair g v + ∑ i : Fin 4, pair (du i) (jet i v)) :
    ∀ f, inner ℝ u (normOp J D T Au B C f) =
      inner ℝ g (J f) + ∑ i : Fin 4, inner ℝ (du i) (D i f) := by
  intro f
  obtain ⟨v,V₀,V₁,V₂,hv,hv₀,hv₁,hv₂,_,hL₀,hL₁,hL₂⟩ :=
    OriginalASDSamePeriodicRealScalarJetsHaveSmoothPhysicalFourierCores.the_same_real_periodic_H2_resolvent_has_an_actual_smooth_physical_core
      r J D T (by simpa only [read_represented] using hJ) (by simpa only [read_represented] using hD)
      (by simpa only [read_represented] using hT) f
  run_tac liftM (recordBoundary "SMOOTH_APPROXIMANTS_FOR_WEAK_TESTS")
  let W (n : ℕ) := combine Au B C (V₀ n) (fun i => V₁ i n) (fun i j => V₂ i j n)
  have hWL : Tendsto W atTop (𝓝 (normOp J D T Au B C f)) := by
    have hCombine : Tendsto W atTop (𝓝 (combine Au B C (J f) (fun i => D i f) (fun i j => T i j f))) :=
      (pinned1365% OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph combined_tendsto)
        Au B C V₀ V₁ V₂ (J f) (fun i => D i f) (fun i j => T i j f) hL₀ hL₁ hL₂
    run_tac liftM (recordBoundary "FIXED_JET_SLOT_LIMIT_BEFORE_OPERATOR_TRANSPORT")
    exact (normOp_apply J D T Au B C f).symm ▸ hCombine
  run_tac liftM (recordBoundary "NORMAL_OPERATOR_LIMIT_FROM_FIXED_JET_SLOTS")
  have hLeft : Tendsto (fun n => inner ℝ u (W n)) atTop
      (𝓝 (inner ℝ u (normOp J D T Au B C f))) := tendsto_const_nhds.inner hWL
  have hZero : Tendsto (fun n => inner ℝ g (V₀ n)) atTop
      (𝓝 (inner ℝ g (J f))) := tendsto_const_nhds.inner hL₀
  have hFirst (i : Fin 4) : Tendsto (fun n => inner ℝ (du i) (V₁ i n)) atTop
      (𝓝 (inner ℝ (du i) (D i f))) := tendsto_const_nhds.inner (hL₁ i)
  run_tac liftM (recordBoundary "FOUR_FIRST_PAIRING_LIMITS")
  have hRight : Tendsto (fun n => inner ℝ g (V₀ n) + ∑ i : Fin 4, inner ℝ (du i) (V₁ i n)) atTop
      (𝓝 (inner ℝ g (J f) + ∑ i : Fin 4, inner ℝ (du i) (D i f))) :=
    hZero.add (tendsto_finsetSum Finset.univ fun i _ => hFirst i)
  run_tac liftM (recordBoundary "SAME_WEAK_PAIRING_LIMITS")
  apply tendsto_nhds_unique_of_forall hLeft hRight
  intro n
  have hRead : (fun z => W n z) =ᵐ[haar] fun z => physicalOp a b c (v n) (physicalRead z) :=
    (pinned1365% OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph physical_jet_read)
      a b c Au B C hA hB hC (v n) (V₀ n) (fun i => V₁ i n) (fun i j => V₂ i j n)
      (hv₀ n) (fun i => hv₁ i n) (fun i j => hv₂ i j n)
  have hReadSum :
      (∑ i : Fin 4, inner ℝ (du i) (V₁ i n)) = ∑ i : Fin 4, pair (du i) (jet i (v n)) :=
    Finset.sum_congr rfl fun i _ => read_inner (du i) (V₁ i n) (jet i (v n)) (hv₁ i n)
  change inner ℝ u (W n) = inner ℝ g (V₀ n) + ∑ i : Fin 4, inner ℝ (du i) (V₁ i n)
  rw [read_inner u (W n) (physicalOp a b c (v n)) hRead,
    read_inner g (V₀ n) (v n) (hv₀ n),hReadSum]
  exact hWeak (v n) (hv n)

private theorem derivative_returns_to_physical {r : ℕ}
    (J : Event r) (D : Fin 4 → Event r)
    (hJ : ∀ f s k, readCoeff s k (J f) = (q k : ℂ)⁻¹ * readCoeff s k f)
    (hD : ∀ f s i k, readCoeff s k (D i f) = frequency i k * readCoeff s k (J f))
    (u : HL r) (du : Fin 4 → HL r)
    (hJet : ∀ i f, inner ℝ (du i) (J f) = -inner ℝ u (D i f)) :
    ∀ i v, SmoothPeriodic v → pair (du i) v = -pair u (jet i v) := by
  intro i v hv
  obtain ⟨f,hf,hfi⟩ := smooth_periodic_is_graph J D hJ hD v hv
  calc
    pair (du i) v = inner ℝ (du i) (J f) := (read_inner _ _ _ hf).symm
    _ = -inner ℝ u (D i f) := hJet i f
    _ = -pair u (jet i v) := congrArg Neg.neg (read_inner _ _ _ (hfi i))

run_cmd recordBoundary "ACTUAL_GRAPH_DENSITY_AND_ALL_PHYSICAL_FIRST_TESTS"

private theorem absorb_first_commutator {r : ℕ} (u du : HL r)
    (i : Fin 4) (q : Phys → ℝ) (hq : SmoothPeriodic q)
    (M L : Event r) (hMu : (fun z => M u z) =ᵐ[haar] fun z => q (physicalRead z) • u z)
    (hMd : (fun z => M du z) =ᵐ[haar] fun z => q (physicalRead z) • du z)
    (hLu : (fun z => L u z) =ᵐ[haar] fun z => jet i q (physicalRead z) • u z)
    (hJet : ∀ v, SmoothPeriodic v → pair du v = -pair u (jet i v))
    (v : Phys → Color r) (hv : SmoothPeriodic v) :
    pair (-(M u)) (jet i v) = pair (M du + L u) v := by
  have hqv := smooth_smul hq hv
  have hb := hJet (fun x => q x • v x) hqv
  have he := funext (jet_smul hq.1 hv.1 i)
  have h₁ : Continuous (fun x => q x • jet i v x) :=
    hq.1.continuous.smul (jet_smooth hv i).1.continuous
  have h₂ : Continuous (fun x => jet i q x • v x) :=
    (jet_smooth hq i).1.continuous.smul hv.1.continuous
  rw [he,pair_add_test u h₁ h₂,← read_smul du (M du) q v hMd,
    ← read_smul u (M u) q (jet i v) hMu,← read_smul u (L u) (jet i q) v hLu] at hb
  rw [pair_neg _ _ (jet_smooth hv i).1.continuous,pair_add _ _ _ hv.1.continuous]
  linarith only [hb]

private theorem same_graph_green {r : ℕ}
    (J : Event r) (D : Fin 4 → Event r) (T : Fin 4 → Fin 4 → Event r)
    (hJ : ∀ f s k, readCoeff s k (J f) = (q k : ℂ)⁻¹ * readCoeff s k f)
    (hD : ∀ f s i k, readCoeff s k (D i f) = frequency i k * readCoeff s k (J f))
    (hT : ∀ f s i j k, readCoeff s k (T i j f) = frequency i k * frequency j k * readCoeff s k (J f))
    (a : Fin 4 → Fin 4 → Phys → ℝ) (b bs : Fin 4 → Phys → EndColor r) (c cs : Phys → EndColor r)
    (Au : Fin 4 → Fin 4 → Event r) (B Bs : Fin 4 → Event r) (C Cs : Event r)
    (hA : ∀ f i j, ∀ᵐ z ∂haar, Au i j f z = a i j (physicalRead z) • f z)
    (hB : ∀ f i, ∀ᵐ z ∂haar, B i f z = b i (physicalRead z) (f z))
    (hBs : ∀ f i, ∀ᵐ z ∂haar, Bs i f z = bs i (physicalRead z) (f z))
    (hC : ∀ f, ∀ᵐ z ∂haar, C f z = c (physicalRead z) (f z))
    (hCs : ∀ f, ∀ᵐ z ∂haar, Cs f z = cs (physicalRead z) (f z))
    (hGreen : ∀ v w, SmoothPeriodic v → SmoothPeriodic w →
      (∫ z : Torus, inner ℝ (physicalOp a b c v (physicalRead z)) (w (physicalRead z)) ∂haar) =
        ∫ z : Torus, inner ℝ (v (physicalRead z)) (physicalOp a bs cs w (physicalRead z)) ∂haar) :
    ∀ f g : HL r, inner ℝ (normOp J D T Au B C f) (J g) =
      inner ℝ (J f) (normOp J D T Au Bs Cs g) := by
  have hCore := fun f =>
    OriginalASDSamePeriodicRealScalarJetsHaveSmoothPhysicalFourierCores.the_same_real_periodic_H2_resolvent_has_an_actual_smooth_physical_core
      r J D T (by simpa only [read_represented] using hJ) (by simpa only [read_represented] using hD)
      (by simpa only [read_represented] using hT) f
  intro f g
  obtain ⟨v,V₀,V₁,V₂,hv,hv₀,hv₁,hv₂,_,hlv₀,hlv₁,hlv₂⟩ := hCore f
  obtain ⟨w,W₀,W₁,W₂,hw,hw₀,hw₁,hw₂,_,hlw₀,hlw₁,hlw₂⟩ := hCore g
  let Vf (n : ℕ) := combine Au B C (V₀ n) (fun i => V₁ i n) (fun i j => V₂ i j n)
  let Wg (n : ℕ) := combine Au Bs Cs (W₀ n) (fun i => W₁ i n) (fun i j => W₂ i j n)
  have hvLim : Tendsto Vf atTop (𝓝 (normOp J D T Au B C f)) := by
    have hCombine : Tendsto Vf atTop (𝓝 (combine Au B C (J f) (fun i => D i f) (fun i j => T i j f))) :=
      (pinned1365% OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph combined_tendsto)
        Au B C V₀ V₁ V₂ (J f) (fun i => D i f) (fun i j => T i j f) hlv₀ hlv₁ hlv₂
    exact (normOp_apply J D T Au B C f).symm ▸ hCombine
  have hwLim : Tendsto Wg atTop (𝓝 (normOp J D T Au Bs Cs g)) := by
    have hCombine : Tendsto Wg atTop (𝓝 (combine Au Bs Cs (J g) (fun i => D i g) (fun i j => T i j g))) :=
      (pinned1365% OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph combined_tendsto)
        Au Bs Cs W₀ W₁ W₂ (J g) (fun i => D i g) (fun i j => T i j g) hlw₀ hlw₁ hlw₂
    exact (normOp_apply J D T Au Bs Cs g).symm ▸ hCombine
  apply tendsto_nhds_unique_of_forall (hvLim.inner hlw₀) (hlv₀.inner hwLim)
  intro n
  have hrV :=
    (pinned1365% OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph physical_jet_read)
      a b c Au B C hA hB hC (v n) (V₀ n) (fun i => V₁ i n) (fun i j => V₂ i j n)
      (hv₀ n) (fun i => hv₁ i n) (fun i j => hv₂ i j n)
  have hrW :=
    (pinned1365% OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph physical_jet_read)
      a bs cs Au Bs Cs hA hBs hCs (w n) (W₀ n) (fun i => W₁ i n) (fun i j => W₂ i j n)
      (hw₀ n) (fun i => hw₁ i n) (fun i j => hw₂ i j n)
  have hV :=
    (pinned1365% OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph inner_congr_physical)
      (Vf n) (W₀ n) _ _ hrV (hw₀ n)
  have hW :=
    (pinned1365% OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph inner_congr_physical)
      (V₀ n) (Wg n) _ _ (hv₀ n) hrW
  change inner ℝ (Vf n) (W₀ n) = inner ℝ (V₀ n) (Wg n)
  rw [hV,hW]
  exact hGreen (v n) (w n) (hv n) (hw n)

private theorem reciprocal_strong_graph {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J P Ps Rp Rs : H →L[ℝ] H) (lambda : ℝ)
    (hRp : (P+lambda • J).comp Rp = ContinuousLinearMap.id ℝ H)
    (hRs : (Ps+lambda • J).comp Rs = ContinuousLinearMap.id ℝ H)
    (hGreen : ∀ f g, inner ℝ (P f) (J g) = inner ℝ (J f) (Ps g))
    (u source : H) (hWeak : ∀ f, inner ℝ u (P f) = inner ℝ source (J f)) :
    ∃ f, J f = u ∧ Ps f = source := by
  let f := Rs (source + lambda • u)
  have hf : (Ps+lambda • J) f = source + lambda • u :=
    DFunLike.congr_fun hRs (source + lambda • u)
  have hShifted (k : H) :
      inner ℝ ((P+lambda • J) k) (J f) = inner ℝ (J k) ((Ps+lambda • J) f) := by
    change inner ℝ (P k+lambda • J k) (J f) = inner ℝ (J k) (Ps f+lambda • J f)
    rw [inner_add_left,inner_add_right,real_inner_smul_right,real_inner_smul_left,hGreen]
  have hFit (k : H) : inner ℝ ((P+lambda • J) k) u = inner ℝ ((P+lambda • J) k) (J f) := by
    rw [hShifted k,hf,real_inner_comm u]
    change inner ℝ u (P k + lambda • J k) = inner ℝ (J k) (source + lambda • u)
    rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,hWeak,
      real_inner_comm (J k) source,real_inner_comm (J k) u]
  have hOnto : (P+lambda • J) (Rp (u-J f)) = u-J f := DFunLike.congr_fun hRp (u-J f)
  have hzero : inner ℝ (u-J f) (u-J f) = 0 := by
    have he := hFit (Rp (u-J f))
    rw [hOnto] at he
    rw [inner_sub_right,he,sub_self]
  have hValue : J f = u := (sub_eq_zero.mp (inner_self_eq_zero.mp hzero)).symm
  change Ps f + lambda • J f = source + lambda • u at hf
  rw [hValue] at hf
  exact ⟨f,hValue,add_right_cancel hf⟩

run_cmd recordBoundary "SAME_ACTUAL_GREEN_DUALITY_AND_STRONG_RECIPROCAL_GRAPH"

set_option linter.style.haveILetI false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_local_periodic_l2_weak_solution_has_its_first_jets_and_inner_strong_h2_graph :
∀ r : ℕ,
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
  let E := EuclideanSpace ℝ (Fin 4);
  let C := EuclideanSpace ℝ (Fin r);
  let A := UnitAddTorus (Fin 4);
  let μ := (volume : Measure A);
  let H := Lp C 2 μ;
  let LC := Lp ℂ 2 μ;
  let F : HilbertBasis (Fin 4 → ℤ) ℂ LC := UnitAddTorus.mFourierBasis;
  let coeff := fun s : Fin r =>
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) s)).compLpL 2 μ;
  let q := fun k : Fin 4 → ℤ => 1 + ∑ i : Fin 4, (k i : ℝ)^2;
  let period := 2 * Real.pi;
  let lattice := fun n : Fin 4 → ℤ => (WithLp.toLp 2 (fun i => period * (n i : ℝ)) : E);
  let physRead := fun z : A => (WithLp.toLp 2
    (period • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : E);
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let EndC := C →L[ℝ] C;
  let IC := ContinuousLinearMap.id ℝ C;
  let IH := ContinuousLinearMap.id ℝ H;
  ∀ (J : H →L[ℝ] H) (D : Fin 4 → H →L[ℝ] H) (T : Fin 4 → Fin 4 → H →L[ℝ] H),
    (∀ (f : H) s k, F.repr (coeff s (J f)) k = ((q k : ℂ)⁻¹) * F.repr (coeff s f) k) →
    (∀ (f : H) s i k,
      F.repr (coeff s (D i f)) k = (Complex.I * (k i : ℂ)) * F.repr (coeff s (J f)) k) →
    (∀ (f : H) s i j k, F.repr (coeff s (T i j f)) k =
      (Complex.I * (k i : ℂ)) * (Complex.I * (k j : ℂ)) * F.repr (coeff s (J f)) k) →
    J - (∑ i : Fin 4, T i i) = IH →
    ∀ (a : Fin 4 → Fin 4 → E → ℝ) (b : Fin 4 → E → EndC) (c : E → EndC) (ε : ℝ),
      0 ≤ ε → 16 * ε < 1 → (∀ i j x, |a i j x| ≤ ε) →
      (∀ i j, ContDiff ℝ ∞ (a i j)) → (∀ i, ContDiff ℝ ∞ (b i)) → ContDiff ℝ ∞ c →
      (∀ (n : Fin 4 → ℤ) x, (∀ i j, a i j (x+lattice n) = a i j x) ∧
        (∀ i, b i (x+lattice n) = b i x) ∧ c (x+lattice n) = c x) →
      let bstar := fun (j : Fin 4) (x : E) =>
        ((∑ i : Fin 4, (fderiv ℝ (a i j) x (dir i) + fderiv ℝ (a j i) x (dir i))) • IC) -
          (b j x).adjoint;
      let cstar := fun x : E =>
        ((∑ i : Fin 4, ∑ j : Fin 4, fderiv ℝ (fun y => fderiv ℝ (a i j) y (dir j)) x (dir i)) • IC) -
          (∑ i : Fin 4, (fderiv ℝ (b i) x (dir i)).adjoint) + (c x).adjoint;
      let Pphys := fun (B : Fin 4 → E → EndC) (Z : E → EndC) (u : E → C) (x : E) =>
        -(∑ i : Fin 4, fderiv ℝ (fun y => fderiv ℝ u y (dir i)) x (dir i)) +
        (∑ i : Fin 4, ∑ j : Fin 4,
          (a i j x) • fderiv ℝ (fun y => fderiv ℝ u y (dir j)) x (dir i)) +
        (∑ i : Fin 4, B i x (fderiv ℝ u x (dir i))) + Z x (u x);
      ∀ (Au : Fin 4 → Fin 4 → H →L[ℝ] H) (Bu Bs : Fin 4 → H →L[ℝ] H) (Cu Cs : H →L[ℝ] H),
        (∀ (f : H) i j, (fun z : A => Au i j f z) =ᵐ[μ] fun z => a i j (physRead z) • f z) →
        (∀ (f : H) i, (fun z : A => Bu i f z) =ᵐ[μ] fun z => b i (physRead z) (f z)) →
        (∀ (f : H) i, (fun z : A => Bs i f z) =ᵐ[μ] fun z => bstar i (physRead z) (f z)) →
        (∀ f : H, (fun z : A => Cu f z) =ᵐ[μ] fun z => c (physRead z) (f z)) →
        (∀ f : H, (fun z : A => Cs f z) =ᵐ[μ] fun z => cstar (physRead z) (f z)) →
        let Pnorm := fun (B : Fin 4 → H →L[ℝ] H) (Z : H →L[ℝ] H) =>
          (-(∑ i : Fin 4, T i i)) + (∑ i : Fin 4, ∑ j : Fin 4, (Au i j).comp (T i j)) +
          (∑ i : Fin 4, (B i).comp (D i)) + Z.comp J;
        let P := Pnorm Bu Cu;
        let Ps := Pnorm Bs Cs;
        let δ := fun {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
          (i : Fin 4) (v : E → F₀) x => fderiv ℝ v x (dir i);
        let m := fun i j x => a i j x - (if i = j then 1 else 0);
        let c0 := fun (χ : E → ℝ) x =>
          ((∑ i : Fin 4, ∑ j : Fin 4, m i j x * δ i (δ j χ) x) • IC) +
            ∑ i : Fin 4, (δ i χ x) • b i x;
        let c1 := fun (χ : E → ℝ) (j : Fin 4) x =>
          ∑ i : Fin 4, (m i j x + m j i x) * δ i χ x;
        let Test := fun (W : Set E) (v : E → C) =>
          ContDiff ℝ ∞ v ∧ (∀ (n : Fin 4 → ℤ) x, v (x+lattice n) = v x) ∧ tsupport v ⊆ W;
        ∀ (W : Set E) (χ η : E → ℝ), IsOpen W →
          ContDiff ℝ ∞ χ → ContDiff ℝ ∞ η →
          (∀ (n : Fin 4 → ℤ) x, χ (x+lattice n) = χ x ∧ η (x+lattice n) = η x) →
          tsupport χ ⊆ W → tsupport η ⊆ interior {x | χ x = 1} →
        ∀ (u g : H),
          (∀ v : E → C, Test W v →
            (∫ z : A, inner ℝ (u z) (Pphys b c v (physRead z)) ∂μ) =
              ∫ z : A, inner ℝ (g z) (v (physRead z)) ∂μ) →
          ∃ (uχ uη source : H) (du : Fin 4 → H) (f : H),
            (fun z : A => uχ z) =ᵐ[μ] (fun z => χ (physRead z) • u z) ∧
            (fun z : A => uη z) =ᵐ[μ] (fun z => η (physRead z) • u z) ∧
            (∀ i h, inner ℝ (du i) (J h) = -inner ℝ uχ (D i h)) ∧
            (∀ i v, ContDiff ℝ ∞ v →
              (∀ (n : Fin 4 → ℤ) x, v (x+lattice n) = v x) →
              (∫ z : A, inner ℝ (du i z) (v (physRead z)) ∂μ) =
                -(∫ z : A, inner ℝ (uχ z) (δ i v (physRead z)) ∂μ)) ∧
            (fun z : A => source z) =ᵐ[μ] (fun z =>
              η (physRead z) • g z - (c0 η (physRead z)).adjoint (uχ z) +
                ∑ j : Fin 4,
                  ((c1 η j (physRead z)) • du j z + (δ j (c1 η j) (physRead z)) • uχ z)) ∧
            J f = uη ∧ Ps f = source


:= by
  classical
  intro r
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  intro E C A μ H LC F coeff q0 period lattice0 dirRead dir0 EndC IC IH
  intro J D T hJ hD hT hFlat a b c ε hε hSmall haε ha hb hc hper
  intro bstar cstar Pphys Au Bu Bs Cu Cs hAu hBu hBs hCu hCs Pnorm P Ps
  intro δ m c0 c1 Test W χ η hW hχ hη hPeriod hSuppχ hSuppη u g hLocal
  have ha0 (i j : Fin 4) : SmoothPeriodic (a i j) := ⟨ha i j,fun k x => (hper k x).1 i j⟩
  have hb0 (i : Fin 4) : SmoothPeriodic (b i) := ⟨hb i,fun k x => (hper k x).2.1 i⟩
  have hχ0 : SmoothPeriodic χ := ⟨hχ,fun k x => (hPeriod k x).1⟩
  have hη0 : SmoothPeriodic η := ⟨hη,fun k x => (hPeriod k x).2⟩
  have hJRead : ∀ f s k, readCoeff s k (J f) = (q k : ℂ)⁻¹ * readCoeff s k f := by
    simpa only [read_represented] using hJ
  have hDRead : ∀ f s i k, readCoeff s k (D i f) = frequency i k * readCoeff s k (J f) := by
    simpa only [read_represented] using hD
  have hTRead : ∀ f s i j k, readCoeff s k (T i j f) =
      frequency i k * frequency j k * readCoeff s k (J f) := by
    simpa only [read_represented] using hT
  have hLocal0 (v : E → C) (hv : SmoothPeriodic v) (hvs : tsupport v ⊆ W) :
      pair u (physicalOp a b c v) = pair g v := hLocal v ⟨hv.1,hv.2,hvs⟩
  obtain ⟨Mχ,Kχ₀,Kχ₁,hMχ,_,_,hOuter⟩ :=
    cutoff_reciprocal a b c ha0 hb0 hc.continuous W χ hχ0 hSuppχ
      u g u hLocal0 (Filter.Eventually.of_forall fun _ _ => rfl)
  let uχ := Mχ u
  let s0 := Mχ g - Kχ₀ u
  let s1 : Fin 4 → H := fun j => -(Kχ₁ j u)
  have hGraphOuter (f : H) :
      inner ℝ uχ (P f) = inner ℝ s0 (J f) + ∑ j : Fin 4, inner ℝ (s1 j) (D j f) :=
    weak_full_graph J D T hJRead hDRead hTRead a b c Au Bu Cu hAu hBu hCu
      uχ s0 s1 hOuter f
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hFirst⟩ :=
    OriginalASDPeriodicReciprocalWeakEquationSuppliesItsFirstMeasuredJets.the_same_shifted_periodic_graph_gives_ordinary_first_jets_from_the_dual_source
      r J D T hJ hD hT hFlat a b c ε hε hSmall haε ha hb hc hper Au Bu Cu hAu hBu hCu
  obtain ⟨du,hDu,_,_⟩ := hFirst uχ s0 s1 hGraphOuter
  have hPhysDu := derivative_returns_to_physical J D hJRead hDRead uχ du hDu
  run_tac liftM (recordBoundary "ACTUAL_OUTER_CUTOFF_AND_FIRST_DERIVATIVES")
  have hEtaInW : tsupport η ⊆ W := by
    intro x hx
    have hOne : χ x = 1 := interior_subset (s := {y : E | χ y = 1}) (hSuppη hx)
    have hxχ : x ∈ Function.support χ := by simp [Function.mem_support,hOne]
    exact hSuppχ (subset_closure hxχ)
  have hSameOnEta : ∀ᵐ z ∂haar, physicalRead z ∈ tsupport η → u z = uχ z := by
    filter_upwards [hMχ u] with z hz hSuppz
    have hOne : χ (physicalRead z) = 1 :=
      interior_subset (s := {y : E | χ y = 1}) (hSuppη hSuppz)
    change u z = Mχ u z
    rw [hz,hOne,one_smul]
  obtain ⟨Mη,Kη₀,Kη₁,hMη,hKη₀,hKη₁,hInner⟩ :=
    cutoff_reciprocal a b c ha0 hb0 hc.continuous W η hη0 hEtaInW u g uχ hLocal0 hSameOnEta
  choose L hL using fun j =>
    scalar_multiplier r (jet j (cutoff₁ a η j)) (jet_smooth (cutoff₁_smooth ha0 hη0 j) j).1.continuous
  let uη := Mη u
  let S := Mη g - Kη₀ uχ
  let Q (j : Fin 4) : H := Kη₁ j (du j) + L j uχ
  let source := S + ∑ j : Fin 4, Q j
  have hQ (j : Fin 4) :
      (fun z => Q j z) =ᵐ[haar] fun z =>
        cutoff₁ a η j (physicalRead z) • du j z + jet j (cutoff₁ a η j) (physicalRead z) • uχ z :=
    (Lp.coeFn_add (Kη₁ j (du j)) (L j uχ)).trans ((hKη₁ j (du j)).add (hL j uχ))
  have hSumRead := (pinned1365% OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph ae_sum_read) Q _ hQ
  have hSrc : (fun z => source z) =ᵐ[haar] fun z =>
      η (physicalRead z) • g z - (cutoff₀ a b η (physicalRead z)).adjoint (uχ z) +
        ∑ j : Fin 4, (cutoff₁ a η j (physicalRead z) • du j z + jet j (cutoff₁ a η j) (physicalRead z) • uχ z) :=
    (Lp.coeFn_add S (∑ j,Q j)).trans
      (((Lp.coeFn_sub (Mη g) (Kη₀ uχ)).trans ((hMη g).sub (hKη₀ uχ))).add hSumRead)
  have hEtaEquation (v : E → C) (hv : SmoothPeriodic v) :
      pair uη (physicalOp a b c v) = pair source v := by
    have hm (j : Fin 4) : pair (-(Kη₁ j uχ)) (jet j v) = pair (Q j) v :=
      absorb_first_commutator uχ (du j) j (cutoff₁ a η j) (cutoff₁_smooth ha0 hη0 j)
        (Kη₁ j) (L j) (hKη₁ j uχ) (hKη₁ j (du j)) (hL j uχ) (hPhysDu j) v hv
    change pair (Mη u) (physicalOp a b c v) = pair (S + ∑ j : Fin 4,Q j) v
    rw [hInner v hv,pair_add _ _ _ hv.1.continuous,pair_sum Q v hv.1.continuous]
    simp only [hm,S]
  have hEtaWeak (v : E → C) (hv : SmoothPeriodic v) :
      pair uη (physicalOp a b c v) = pair source v + ∑ i : Fin 4, pair (0 : H) (jet i v) := by
    have hz (i : Fin 4) : pair (0 : H) (jet i v) = 0 := by
      let mj := read_mem (jet i v) (jet_smooth hv i).1.continuous
      rw [← read_inner (0 : H) (mj.toLp _) (jet i v) mj.coeFn_toLp,inner_zero_left]
    simpa only [hz,Finset.sum_const_zero,add_zero] using hEtaEquation v hv
  have hEtaGraph (h : H) : inner ℝ uη (P h) = inner ℝ source (J h) := by
    have he := weak_full_graph J D T hJRead hDRead hTRead a b c Au Bu Cu hAu hBu hCu
      uη source (fun _ => 0) hEtaWeak h
    simpa only [inner_zero_left,Finset.sum_const_zero,add_zero] using he
  run_tac liftM (recordBoundary "SAME_INNER_CUTOFF_AND_BOTH_LITERAL_FIRST_SOURCE_TERMS")
  obtain ⟨lambda,Rp,Rs,_,_,hRp,_,hRs,_,_,_⟩ :=
    OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph.the_actual_periodic_weak_adjoint_graph_is_the_same_strong_H2_graph
      r J D T hJ hD hT hFlat a b c ε hε hSmall haε ha hb hc hper Au Bu Bs Cu Cs hAu hBu hBs hCu hCs
  have hPhysicalGreen (v w : E → C) (hv : SmoothPeriodic v) (hw : SmoothPeriodic w) :
      (∫ z : A, inner ℝ (physicalOp a b c v (dirRead z)) (w (dirRead z)) ∂μ) =
        ∫ z : A, inner ℝ (v (dirRead z)) (physicalOp a bstar cstar w (dirRead z)) ∂μ := by
    have hh :=
      ((OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart.the_actual_periodic_scalar_operator_and_formal_adjoint_have_the_same_second_order_coefficients
        r a b c ha hb hc hper).2.2.2.2 (0 : ℝ) v w hv.1 hw.1 hv.2 hw.2).2.2
    simpa only [zero_smul,add_zero] using hh
  have hGreen (f h : H) : inner ℝ (P f) (J h) = inner ℝ (J f) (Ps h) :=
    same_graph_green J D T hJRead hDRead hTRead a b bstar c cstar Au Bu Bs Cu Cs
      hAu hBu hBs hCu hCs hPhysicalGreen f h
  obtain ⟨f,hJf,hPsf⟩ :=
    reciprocal_strong_graph J P Ps Rp Rs lambda hRp hRs hGreen uη source hEtaGraph
  exact ⟨uχ,uη,source,du,f,hMχ u,hMη u,hDu,fun i v hv hp => hPhysDu i v ⟨hv,hp⟩,
    hSrc,hJf,hPsf⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDTwoNestedPeriodicCutoffsRegularizeTheSameReciprocalDistribution
