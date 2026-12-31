import KnotHolonomy.ProofExecution20261113.OriginalVanishingEndPathKillsTheActualLiftAboveThree

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalASDLinearizationToNativeFredholm
  (actualCompletedHeight actualCompletedHeight_continuous actualCompletedHeight_openEnd)

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 32000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 2200000
set_option linter.style.haveILetI false

open OriginalVanishingEndPathKillsTheActualLiftAboveThree

namespace KnotHolonomy.ProofExecution20261113.OriginalZeroFixedEndsKillTheActualWeakProjectionAboveThree

universe u

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

/-- Only the fixed coefficients have to vanish. At the endpoint t = 3 the
open support condition on the bump still excludes its contribution. -/
private theorem actual_path_stops
    (P : CobordismPerturbations.Data K)
    (hc : P.CutoffConditions) (hf : ∀ e, P.fixed e = 0) (e : Bool) (t : ℝ) (ht : 3 ≤ t) :
    P.cutoff e t • P.fixed e + P.bump e t • P.transition e = 0 := by
  have hout : t ∉ tsupport (P.bump e) := fun h => (not_lt_of_ge ht) (hc.bump_support e h).2
  have hb : P.bump e t = 0 := image_eq_zero_of_notMem_tsupport hout
  rw [hf e, hb, smul_zero, zero_smul, add_zero]

/-- All three terms use the same L² space. Subtraction there produces a
representative of the projected lift from the three given reads. -/
private theorem separate_lift {Y E : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] {μ : Measure Y}
    (s p d : Lp E 2 μ) (F W D : Y → E)
    (hs : ∀ᵐ q ∂μ, s q = F q + W q + D q)
    (hp : (fun q => p q) =ᵐ[μ] F) (hd : D =ᵐ[μ] fun q => d q) :
    (fun q => (s - p - d) q) =ᵐ[μ] W := by
  filter_upwards [hs, hp, hd, Lp.coeFn_sub s p, Lp.coeFn_sub (s - p) d]
    with q hslot hproj hbody hsub htotal
  change (s - p) q = s q - p q at hsub
  change (s - p - d) q = (s - p) q - d q at htotal
  change p q = F q at hproj
  change D q = d q at hbody
  rw [htotal, hsub, hslot, hproj, hbody]
  abel

/-- Restriction of the graph equation at a point where both the interior
term and the lift vanish, retaining both reads of the projection. -/
private theorem slot_on_region {Y E : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] {μ : Measure Y}
    (A T : Y → Prop) (s p d : Lp E 2 μ) (F : Y → E)
    (hp : (fun q => p q) =ᵐ[μ] F)
    (hd : ∀ᵐ q ∂μ, A q → d q = 0)
    (hz : ∀ᵐ q ∂μ, A q → T q → (s - p - d) q = 0) :
    ∀ᵐ q ∂μ, A q → T q → s q = p q ∧ s q = F q := by
  filter_upwards [hd, hz, hp, Lp.coeFn_sub s p, Lp.coeFn_sub (s - p) d]
    with q hbody hlift hproj hsub htotal hA hT
  change (s - p) q = s q - p q at hsub
  change (s - p - d) q = (s - p) q - d q at htotal
  have heq := hlift hA hT
  rw [htotal, hsub, hbody hA, sub_zero] at heq
  have he : s q = p q := sub_eq_zero.mp heq
  exact ⟨he, he.trans hproj⟩

/-- Equality of the two moving reads on a region passes to the limit by a
single subsequence of their difference. No measurability of the predicate
or separate pointwise convergence of the two sequences is needed. -/
private theorem residual_limit {Y E : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] {μ : Measure Y} (T : Y → Prop)
    (s p : ℕ → Lp E 2 μ) (u : Lp E 2 μ)
    (hs : Tendsto s atTop (𝓝 0)) (hp : Tendsto p atTop (𝓝 u))
    (he : ∀ n, ∀ᵐ q ∂μ, T q → s n q = p n q) :
    ∀ᵐ q ∂μ, T q → u q = 0 := by
  have hlim : Tendsto (fun n => p n - s n) atTop (𝓝 u) := by
    simpa only [sub_zero] using hp.sub hs
  obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hzero (n : ℕ) : ∀ᵐ q ∂μ, T q → (p n - s n) q = 0 := by
    filter_upwards [he n, Lp.coeFn_sub (p n) (s n)] with q hq hsub ht
    change (p n - s n) q = p n q - s n q at hsub
    rw [hsub, hq ht, sub_self]
  filter_upwards [hφ, ae_all_iff.mpr hzero] with q hq hz ht
  apply tendsto_nhds_unique hq
  exact tendsto_const_nhds.congr fun n => (hz (φ n) ht).symm

set_option maxHeartbeats 750000 in
/-- Each actual graph row uses the given table value and the projection
obtained by continuity from the original weak curvature. -/
private theorem graph_row_on_tail
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    («Π₀» : FamilyAt K) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
    (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ)
    (Ω : ActualCore S → Coefficients → PhysicalBodyRead S) (b : Coefficients)
    (a : ActualCore S) (y : EquationSpace S) (F W : ASDClosedGraph.TwoForm S.bundle)
    (proj : S.Configuration → PhysicalBodyRead S)
    (hpath : ∀ e t, 3 ≤ t → path e t = 0)
    (hrow : fullCoreRows S «Π₀» V path γ ε C M L B Ω b a y F W) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
    (∀ᵐ q ∂S.measure, ActiveEnd S q → Ω a b q = 0) →
    (∀ x H, sameNativeWeakCurvature S x H →
      (fun q => proj x q) =ᵐ[S.measure] readOriginalFullCurvature S (plus H)) →
    ∀ᵐ q ∂S.measure, ActiveEnd S q → 3 ≤ actualCompletedHeight disk q.val →
      y.val.ofLp 0 q = proj (actualCoreOf S a) q ∧
      y.val.ofLp 0 q = readOriginalFullCurvature S (plus F) q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro plus hoff hproj
  obtain ⟨A, R, D, d, hproto, _, hs, _, hDread, hjet, heq⟩ := hrow
  let read := readOriginalFullCurvature S
  let p := proj (actualCoreOf S a)
  let s : PhysicalBodyRead S := y.val.ofLp 0
  have hp : (fun q => p q) =ᵐ[S.measure] read (plus F) :=
    hproj (actualCoreOf S a) F hproto.2.2
  have hslot : ∀ᵐ q ∂S.measure,
      s q = read (plus F) q + read (plus W) q + read D q :=
    high_graph_zero_slot S d y (plus F) (plus W) D hjet heq
  have hz : (fun q => (s - p - Ω a b) q) =ᵐ[S.measure] read (plus W) :=
    separate_lift s p (Ω a b) (read (plus F)) (read (plus W)) (read D) hslot hp hDread
  have htail := vanishing_end_path_kills_the_actual_lift_above_three
    S hG «Π₀» V path γ ε C M L B a R F W hpath hs (s - p - Ω a b) hz
  exact slot_on_region (ActiveEnd S) (fun q => 3 ≤ actualCompletedHeight disk q.val)
    s p (Ω a b) (read (plus F)) hp hoff htail

set_option maxHeartbeats 650000 in
/-- Both limiting reads come from the same graph convergence. The slot is
the actual order-zero projection of the equation space. -/
private theorem two_graph_limits
    (S : ASDSetup.Raw.{u} disk ν omega)
    (x : S.Configuration) (a : ℕ → ActualCore S) (y : ℕ → EquationSpace S)
    (proj : S.Configuration → PhysicalBodyRead S) (hproj : Continuous proj)
    (hlim : ∃ z : EquationSpace S, z.val = 0 ∧
      Tendsto (fun n => (actualCoreOf S (a n), y n)) atTop (𝓝 (x, z))) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    Tendsto (fun n => (y n).val.ofLp 0) atTop (𝓝 (0 : PhysicalBodyRead S)) ∧
    Tendsto (fun n => proj (actualCoreOf S (a n))) atTop (𝓝 (proj x)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  obtain ⟨z, hz, hpair⟩ := hlim
  let slot : ASDDomains.JetSpace S.measure 2 (S.order-2) →L[ℝ] PhysicalBodyRead S :=
    PiLp.proj 2 _ 0
  have ha : Tendsto (fun n => actualCoreOf S (a n)) atTop (𝓝 x) :=
    (continuous_fst.tendsto _).comp hpair
  have hy : Tendsto (fun n => y n) atTop (𝓝 z) :=
    (continuous_snd.tendsto _).comp hpair
  have hslot : Tendsto (fun n => slot (y n).val) atTop (𝓝 (slot z.val)) :=
    (slot.continuous.tendsto _).comp ((continuous_subtype_val.tendsto _).comp hy)
  rw [hz, map_zero] at hslot
  exact ⟨hslot, (hproj.tendsto x).comp ha⟩

set_option maxHeartbeats 850000 in
/-- For the same interior table, same transition coefficients and same
trace, every weak representative has vanishing physical self-dual read on
both tails. The first conclusion is the exact equation slot of each sample. -/
theorem zero_fixed_ends_kill_the_actual_weak_projection_above_three :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (X : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S X value further D Ω →
      ∀ (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e)),
        P.CutoffConditions → (∀ e, P.fixed e = 0) →
        ∀ (γ : ℝ) (ε C M L B : Bool → ℝ) (b : Coefficients)
          (x : S.Configuration) (a : ℕ → ActualCore S)
          (y : ℕ → EquationSpace S) (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
          let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
          actualFullZeroTrace S P.family V path γ ε C M L B Ω b x a y F W →
          (∀ n, ∀ᵐ q ∂S.measure, ActiveEnd S q → 3 ≤ actualCompletedHeight disk q.val →
            (y n).val.ofLp 0 q = readOriginalFullCurvature S (plus (F n)) q) ∧
          ∀ H, sameNativeWeakCurvature S x H →
            ∀ᵐ q ∂S.measure, ActiveEnd S q → 3 ≤ actualCompletedHeight disk q.val →
              readOriginalFullCurvature S (plus H) q = 0 := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hν hG hNormal hFlat hFrames X value further D Ω htable
    P V hc hf γ ε C M L B b x a y F W path plus htrace
  have hpath : ∀ e t, 3 ≤ t → path e t = 0 := actual_path_stops P hc hf
  have hoff (a₀ : ActualCore S) :
      ∀ᵐ q ∂S.measure, ActiveEnd S q → Ω a₀ b q = 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := htable.2.2 a₀
    exact h b
  obtain ⟨raw, proj, _, hcont, _, hboth⟩ :=
    actual_continuous_reads S hν hG hNormal hFlat hFrames
  have hproj (x₀ : S.Configuration) (H : ASDClosedGraph.TwoForm S.bundle)
      (hH : sameNativeWeakCurvature S x₀ H) :
      (fun q => proj x₀ q) =ᵐ[S.measure] readOriginalFullCurvature S (plus H) :=
    (hboth x₀ H hH).2
  have hsample (n : ℕ) :
      ∀ᵐ q ∂S.measure, ActiveEnd S q → 3 ≤ actualCompletedHeight disk q.val →
        (y n).val.ofLp 0 q = proj (actualCoreOf S (a n)) q ∧
        (y n).val.ofLp 0 q = readOriginalFullCurvature S (plus (F n)) q :=
    graph_row_on_tail S hG P.family V path γ ε C M L B Ω b
      (a n) (y n) (F n) (W n) proj hpath (htrace.2 n) (hoff (a n)) hproj
  constructor
  · intro n
    filter_upwards [hsample n] with q hq ha ht
    exact (hq ha ht).2
  obtain ⟨hs, hp⟩ := two_graph_limits S x a y proj hcont htrace.1
  let T := fun q : NativeP S => ActiveEnd S q ∧ 3 ≤ actualCompletedHeight disk q.val
  let s : ℕ → PhysicalBodyRead S := fun n => (y n).val.ofLp 0
  let p := fun n => proj (actualCoreOf S (a n))
  have heq (n : ℕ) : ∀ᵐ q ∂S.measure, T q → s n q = p n q := by
    filter_upwards [hsample n] with q hq ht
    exact (hq ht.1 ht.2).1
  have hvan : ∀ᵐ q ∂S.measure, T q → proj x q = 0 :=
    residual_limit T s p (proj x) hs hp heq
  intro H hH
  filter_upwards [hproj x H hH, hvan] with q hq hz ha ht
  exact hq.symm.trans (hz ⟨ha, ht⟩)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (X : ℕ → Atom S) (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (D : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S X value further D Ω →
      ∀ (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e)),
        P.CutoffConditions → (∀ e, P.fixed e = 0) →
        ∀ (γ : ℝ) (ε C M L B : Bool → ℝ) (b : Coefficients)
          (x : S.Configuration) (a : ℕ → ActualCore S)
          (y : ℕ → EquationSpace S) (F W : ℕ → ASDClosedGraph.TwoForm S.bundle),
          let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
          let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
          actualFullZeroTrace S P.family V path γ ε C M L B Ω b x a y F W →
          (∀ n, ∀ᵐ q ∂S.measure, ActiveEnd S q → 3 ≤ actualCompletedHeight disk q.val →
            (y n).val.ofLp 0 q = readOriginalFullCurvature S (plus (F n)) q) ∧
          ∀ H, sameNativeWeakCurvature S x H →
            ∀ᵐ q ∂S.measure, ActiveEnd S q → 3 ≤ actualCompletedHeight disk q.val →
              readOriginalFullCurvature S (plus H) q = 0 := zero_fixed_ends_kill_the_actual_weak_projection_above_three.{u}

end KnotHolonomy.ProofExecution20261113.OriginalZeroFixedEndsKillTheActualWeakProjectionAboveThree
