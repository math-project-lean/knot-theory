import KnotHolonomy.ProofExecution20261113.OriginalTheVerySamePhysicalSolutionIsASmoothOneFormInEachRegularChart

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Classical _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal InnerProductSpace Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 8100

open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmoothCovectorOnTheEntireActualChartForTheSelectedPhysicalSolution

universe u

-- A continuous reading of the same measurable field is forced on every
-- open overlap. Neither Y nor any of its values at exceptional points
-- are required to be continuous.
private theorem agree_on_open
    {U : Set V} (hU : IsOpen U)
    {H K Y : V → Fin 4 → ℝ}
    (hH : ∀ i, ContinuousOn (fun w => H w i) U)
    (hK : ∀ i, ContinuousOn (fun w => K w i) U)
    (aH : H =ᵐ[volume.restrict U] Y)
    (aK : K =ᵐ[volume.restrict U] Y) :
    EqOn H K U := by
  have h : H =ᵐ[volume.restrict U] K := aH.trans aK.symm
  exact Measure.eqOn_open_of_ae_eq h hU
    (continuousOn_pi.2 hH) (continuousOn_pi.2 hK)

private theorem agree_on_overlap
    {U W : Set V} (hU : IsOpen U) (hW : IsOpen W)
    {H K Y : V → Fin 4 → ℝ}
    (hH : ∀ i, ContDiffOn ℝ ∞ (fun w => H w i) U)
    (hK : ∀ i, ContDiffOn ℝ ∞ (fun w => K w i) W)
    (aH : H =ᵐ[volume.restrict U] Y)
    (aK : K =ᵐ[volume.restrict W] Y) :
    EqOn H K (U ∩ W) := by
  have left : H =ᵐ[volume.restrict (U ∩ W)] Y :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left aH
  have right : K =ᵐ[volume.restrict (U ∩ W)] Y :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right aK
  exact agree_on_open (hU.inter hW)
    (fun i => (hH i).continuousOn.mono inter_subset_left)
    (fun i => (hK i).continuousOn.mono inter_subset_right)
    left right

-- Take the value from the patch centred at each point. On a fixed
-- patch this entire function agrees pointwise with its smooth reading.
private theorem patch_values
    (T : Set V) (U : T → Set V)
    (hcenter : ∀ x : T, x.val ∈ U x)
    (hsub : ∀ x : T, U x ⊆ T)
    (L : T → V → Fin 4 → ℝ)
    (hcompat : ∀ x z : T, EqOn (L x) (L z) (U x ∩ U z)) :
    ∃ H : V → Fin 4 → ℝ, ∀ x : T, EqOn H (L x) (U x) := by
  let H : V → Fin 4 → ℝ :=
    fun w => if hw : w ∈ T then L ⟨w, hw⟩ w else 0
  refine ⟨H, ?_⟩
  intro x w hw
  have ht : w ∈ T := hsub x hw
  let z : T := ⟨w, ht⟩
  have hz : w ∈ U z := hcenter z
  have hval : H w = L z w := by
    dsimp only [H, z]
    rw [dite_eq_left ht]
  exact hval.trans (hcompat z x ⟨hz, hw⟩)

private theorem smooth_from_patches
    {T : Set V} (U : T → Set V)
    (hopen : ∀ x, IsOpen (U x))
    (hcenter : ∀ x : T, x.val ∈ U x)
    (L : T → V → Fin 4 → ℝ)
    (hsmooth : ∀ x i, ContDiffOn ℝ ∞ (fun w => L x w i) (U x))
    (H : V → Fin 4 → ℝ)
    (hpatch : ∀ x : T, EqOn H (L x) (U x)) :
    ∀ i, ContDiffOn ℝ ∞ (fun w => H w i) T := by
  intro i w hw
  let x : T := ⟨w, hw⟩
  have hnb : U x ∈ 𝓝 w := (hopen x).mem_nhds (hcenter x)
  have heq : (fun z => H z i) =ᶠ[𝓝 w] (fun z => L x z i) := by
    filter_upwards [hnb] with z hz
    exact congrFun (hpatch x hz) i
  have hat : ContDiffAt ℝ ∞ (fun z => L x z i) w :=
    (hsmooth x i).contDiffAt hnb
  exact (hat.congr_of_eventuallyEq heq).contDiffWithinAt

-- Each patch can have its own exceptional set. Reduce to a countable
-- subcover before taking their union, keeping equality of all four
-- components simultaneously.
private theorem ae_from_patches
    {T : Set V} (U : T → Set V)
    (hopen : ∀ x, IsOpen (U x))
    (hcenter : ∀ x : T, x.val ∈ U x)
    (L : T → V → Fin 4 → ℝ)
    (H Y : V → Fin 4 → ℝ)
    (hpatch : ∀ x : T, EqOn H (L x) (U x))
    (hae : ∀ x : T, L x =ᵐ[volume.restrict (U x)] Y) :
    H =ᵐ[volume.restrict T] Y := by
  have hlocal : ∀ x : T, H =ᵐ[volume.restrict (U x)] Y := by
    intro x
    have heq : H =ᵐ[volume.restrict (U x)] L x :=
      ae_restrict_of_forall_mem (hopen x).measurableSet
        (fun _ hw => hpatch x hw)
    exact heq.trans (hae x)
  obtain ⟨I, hcount, hcover⟩ :=
    TopologicalSpace.isOpen_iUnion_countable U hopen
  have hsub : T ⊆ ⋃ x ∈ I, U x := by
    rw [hcover]
    intro w hw
    exact mem_iUnion.mpr ⟨⟨w, hw⟩, hcenter ⟨w, hw⟩⟩
  have hu : H =ᵐ[volume.restrict (⋃ x ∈ I, U x)] Y :=
    (ae_eq_restrict_biUnion_iff U hcount H Y).2 (fun x _ => hlocal x)
  exact ae_restrict_of_ae_restrict_of_subset hsub hu

private theorem assemble_reading
    (T : Set V) (Y : V → Fin 4 → ℝ)
    (hloc : ∀ x : T, ∃ U : Set V, IsOpen U ∧ x.val ∈ U ∧ U ⊆ T ∧
      ∃ L : V → Fin 4 → ℝ, (∀ i, ContDiffOn ℝ ∞ (fun w => L w i) U) ∧
        L =ᵐ[volume.restrict U] Y) :
    ∃ H : V → Fin 4 → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun w => H w i) T) ∧
      H =ᵐ[volume.restrict T] Y ∧
      ∀ U : Set V, IsOpen U → U ⊆ T →
        ∀ H' : V → Fin 4 → ℝ,
          (∀ i, ContinuousOn (fun w => H' w i) U) →
          H' =ᵐ[volume.restrict U] Y → EqOn H H' U := by
  choose U hopen hcenter hsub hread using hloc
  choose L hsmooth hae using hread
  have hcompat : ∀ x z : T, EqOn (L x) (L z) (U x ∩ U z) := by
    intro x z
    exact agree_on_overlap (hopen x) (hopen z)
      (hsmooth x) (hsmooth z) (hae x) (hae z)
  obtain ⟨H, hpatch⟩ := patch_values T U hcenter hsub L hcompat
  have hH := smooth_from_patches U hopen hcenter L hsmooth H hpatch
  have aH := ae_from_patches U hopen hcenter L H Y hpatch hae
  refine ⟨H, hH, aH, ?_⟩
  intro W hW hWT K hK aK
  have aHW : H =ᵐ[volume.restrict W] Y :=
    ae_restrict_of_ae_restrict_of_subset hWT aH
  exact agree_on_open hW (fun i => (hH i).continuousOn.mono hWT) hK aHW aK

theorem one_smooth_covector_on_the_entire_actual_chart_for_the_selected_physical_solution :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hS : S.GeometryConditions),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let H₁ := Lp V₁ 2 μ;
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let _ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : Forms) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : Forms) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : Forms //
    (∀ q, hodge β q = β q) ∧
    CovariantSobolev.SmoothTensor ℝ (tensor β) ∧
    (∃ Q : Set M, IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) ∧
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν chart;
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v) ∧
    MemLp (readZero β) 2 μ ∧ MemLp (readOne β) 2 μ};
  let graph := fun β : Core => (WithLp.toLp 2
    (β.property.2.2.2.2.1.toLp (readZero β.val), β.property.2.2.2.2.2.toLp (readOne β.val)) :
      WithLp 2 (H₂ × H₃));
  let X := (Submodule.span ℝ (range graph)).topologicalClosure;
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let _Z := fun x : X => (WithLp.ofLp x.val).1;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
  ∀ δ : X →L[ℝ] H₁,
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ k : Fin 4, A x q (k,k,i))) →
    ∀ p : P,
      let c := extChartAt (𝓡 4) p;
      let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
        fun q => mfderiv (𝓡 4) (𝓡 4) c q;
      let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
      let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
        fun V i k => (V k).ofLp i;
      let _ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
      let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm z) :=
        fun z => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target z;
      ∀ (f : H₂) (y : H₁), y ∈ range δ → Tests f y →
        ∀ γ : Forms,
          ContDiffOn ℝ ∞ (fun w => (γ (c.symm w)).compContinuousLinearMap (E w)) c.target →
          ((fun q => f q) =ᵐ[μ] readZero γ) →
        let y' := fun w : Model 4 => y (c.symm w);
        let Y := fun (w : Model 4) (i : Fin 4) =>
          ∑ k : Fin 4, (mat (F w))⁻¹ k i * y' w k;
        ∃ H : V → Fin 4 → ℝ,
          (∀ i, ContDiffOn ℝ ∞ (fun w => H w i) c.target) ∧
          H =ᵐ[volume.restrict c.target] Y ∧
          ∀ U : Set V, IsOpen U → U ⊆ c.target →
            ∀ H' : V → Fin 4 → ℝ,
              (∀ i, ContinuousOn (fun w => H' w i) U) →
              H' =ᵐ[volume.restrict U] Y → EqOn H H' U := by
  intro K₀ disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ Forms _ε e Dref tensor hodge readZero readOne
    Core graph X A _Z hFrames traceRead Tests δ hδ p c j F mat _ρ E
    f y hy htest γ hγ heq y' Y
  refine assemble_reading c.target Y ?_
  intro x
  exact OriginalTheVerySamePhysicalSolutionIsASmoothOneFormInEachRegularChart.the_very_same_physical_solution_is_a_smooth_one_form_in_each_regular_chart
    S hS hFrames δ hδ p x.val x.property f y hy htest γ hγ heq

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hS : S.GeometryConditions),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let H₁ := Lp V₁ 2 μ;
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let _ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : Forms) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : Forms) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : Forms //
    (∀ q, hodge β q = β q) ∧
    CovariantSobolev.SmoothTensor ℝ (tensor β) ∧
    (∃ Q : Set M, IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) ∧
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν chart;
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v) ∧
    MemLp (readZero β) 2 μ ∧ MemLp (readOne β) 2 μ};
  let graph := fun β : Core => (WithLp.toLp 2
    (β.property.2.2.2.2.1.toLp (readZero β.val), β.property.2.2.2.2.2.toLp (readOne β.val)) :
      WithLp 2 (H₂ × H₃));
  let X := (Submodule.span ℝ (range graph)).topologicalClosure;
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let _Z := fun x : X => (WithLp.ofLp x.val).1;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
  ∀ δ : X →L[ℝ] H₁,
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ k : Fin 4, A x q (k,k,i))) →
    ∀ p : P,
      let c := extChartAt (𝓡 4) p;
      let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
        fun q => mfderiv (𝓡 4) (𝓡 4) c q;
      let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
      let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
        fun V i k => (V k).ofLp i;
      let _ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
      let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm z) :=
        fun z => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target z;
      ∀ (f : H₂) (y : H₁), y ∈ range δ → Tests f y →
        ∀ γ : Forms,
          ContDiffOn ℝ ∞ (fun w => (γ (c.symm w)).compContinuousLinearMap (E w)) c.target →
          ((fun q => f q) =ᵐ[μ] readZero γ) →
        let y' := fun w : Model 4 => y (c.symm w);
        let Y := fun (w : Model 4) (i : Fin 4) =>
          ∑ k : Fin 4, (mat (F w))⁻¹ k i * y' w k;
        ∃ H : V → Fin 4 → ℝ,
          (∀ i, ContDiffOn ℝ ∞ (fun w => H w i) c.target) ∧
          H =ᵐ[volume.restrict c.target] Y ∧
          ∀ U : Set V, IsOpen U → U ⊆ c.target →
            ∀ H' : V → Fin 4 → ℝ,
              (∀ i, ContinuousOn (fun w => H' w i) U) →
              H' =ᵐ[volume.restrict U] Y → EqOn H H' U := one_smooth_covector_on_the_entire_actual_chart_for_the_selected_physical_solution.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneSmoothCovectorOnTheEntireActualChartForTheSelectedPhysicalSolution
