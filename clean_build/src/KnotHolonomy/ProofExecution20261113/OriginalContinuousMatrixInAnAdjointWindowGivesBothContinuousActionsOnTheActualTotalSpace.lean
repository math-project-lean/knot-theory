import KnotHolonomy.ProofExecution20261113.OriginalSpecialUnitaryValuesHaveOneContinuousScalarAndAdjointReadingInAllFrames
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
set_option maxHeartbeats 57000000
set_option synthInstance.maxHeartbeats 1500000
open OriginalSpecialUnitaryValuesHaveOneContinuousScalarAndAdjointReadingInAllFrames

namespace KnotHolonomy.ProofExecution20261113.OriginalContinuousMatrixInAnAdjointWindowGivesBothContinuousActionsOnTheActualTotalSpace

universe u

section BundleCalculations

variable {K : Representative} {disk : ImmersedDisk K}
  {G : Completion.Geometry disk} (E : FramedSU2Bundle.{u} disk G)

/-- In a fixed trivialization of the adjoint bundle, take an ordinary
continuous model-valued function back to the actual adjoint bundle. -/
private theorem read_section
    (J : ASDAdjoint.Geometry E) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    let P := ASDGeometry.Complement G
    ∀ (a : P) (O : Set P) (r : P → V),
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      O ⊆ T.baseSet → ContinuousOn r O →
      ContinuousOn (fun q : P =>
        (⟨q, T.symm q (r q)⟩ : TotalSpace V (ASDAdjoint.Fiber E))) O := by
  let := J.fiberBundle
  let := J.vectorBundle
  let P := ASDGeometry.Complement G
  intro _P a O r
  let T := trivializationAt V (ASDAdjoint.Fiber E) a
  intro _T hO hr
  have hp : ContinuousOn (fun q : P => (q, r q)) O :=
    continuousOn_id.prodMk hr
  have ht : MapsTo (fun q : P => (q, r q)) O (T.baseSet ×ˢ (Set.univ : Set V)) := by
    intro q hq
    exact ⟨hO hq, Set.mem_univ _⟩
  exact T.continuousOn_symm.comp hp ht

/-- The inclusion is smooth as a map to the real Hom bundle. Pull it
back along the projection before evaluating at the tautological vector. -/
private theorem evaluate_section
    (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let X := ASDWeightedGauge.OriginalTotal E
    ∀ (O : Set P) (r : ∀ q : P, ASDAdjoint.Fiber E q),
      ContinuousOn (fun q : P =>
        (⟨q, r q⟩ : TotalSpace V (ASDAdjoint.Fiber E))) O →
      ContinuousOn (fun z : X =>
        (⟨z.proj, ASDAdjoint.AdjointFiber.toEnd _ (r z.proj) z.snd⟩ : X))
        ((fun z : X => z.proj) ⁻¹' O) := by
  let := G.ambientCharts
  let := G.ambientManifold
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  let P := ASDGeometry.Complement G
  let X := ASDWeightedGauge.OriginalTotal E
  intro _P _X O r hr
  let p : X → P := fun z => z.proj
  let Y := p ⁻¹' O
  let v : ∀ z : X, E.Fiber (p z) := fun z => z.snd
  let F : ∀ z : X, E.Fiber (p z) →L[ℝ] E.Fiber (p z) :=
    fun z => (ASDAdjoint.AdjointFiber.toEnd _ (r (p z))).restrictScalars ℝ
  have hp : Continuous p := FiberBundle.continuous_proj SU2Model E.Fiber
  have hmap : MapsTo p Y O := fun _ hz => hz
  have hrp : ContinuousOn (fun z : X =>
      (⟨p z, r (p z)⟩ : TotalSpace V (ASDAdjoint.Fiber E))) Y :=
    hr.comp hp.continuousOn hmap
  have hF : ContinuousOn (fun z : X =>
      (⟨p z, F z⟩ : TotalSpace (SU2Model →L[ℝ] SU2Model)
        (fun q : P => E.Fiber q →L[ℝ] E.Fiber q))) Y :=
    J.inclusion_smooth.continuous.comp_continuousOn hrp
  have hv : ContinuousOn (fun z : X => (⟨p z, v z⟩ : X)) Y :=
    continuousOn_id
  exact ContinuousOn.clm_bundle_apply
    (F₁ := SU2Model) (F₂ := SU2Model)
    (E₁ := E.Fiber) (E₂ := E.Fiber) (𝕜 := ℝ)
    (b := p) (v := v) (ϕ := F) hF hv

/-- Use the same original real bundle chart for both vectors. The chart
need only be linear near the chosen point. -/
private theorem combine_actions
    (Y : Set (ASDWeightedGauge.OriginalTotal E))
    (c : ASDWeightedGauge.OriginalTotal E → ℝ)
    (w : ∀ z : ASDWeightedGauge.OriginalTotal E, E.Fiber z.proj)
    (hc : ContinuousOn c Y)
    (hw : ContinuousOn (fun z => (⟨z.proj, w z⟩ : ASDWeightedGauge.OriginalTotal E)) Y) :
    let X := ASDWeightedGauge.OriginalTotal E
    ContinuousOn (fun z : X => (⟨z.proj, c z • z.snd + w z⟩ : X)) Y ∧
    ContinuousOn (fun z : X => (⟨z.proj, c z • z.snd - w z⟩ : X)) Y := by
  let X := ASDWeightedGauge.OriginalTotal E
  let p : X → ASDGeometry.Complement G := fun z => z.proj
  have hp : Continuous p := FiberBundle.continuous_proj SU2Model E.Fiber
  let plus : X → X := fun z => ⟨z.proj, c z • z.snd + w z⟩
  let minus : X → X := fun z => ⟨z.proj, c z • z.snd - w z⟩
  suffices h : ∀ z ∈ Y, ContinuousWithinAt plus Y z ∧ ContinuousWithinAt minus Y z from
    ⟨fun z hz => (h z hz).1, fun z hz => (h z hz).2⟩
  intro z hz
  let U := trivializationAt SU2Model E.Fiber z.proj
  have hU : z.proj ∈ U.baseSet := mem_baseSet_trivializationAt SU2Model E.Fiber _
  have hnear : ∀ᶠ y in 𝓝[Y] z, y.proj ∈ U.baseSet :=
    (hp.continuousWithinAt : ContinuousWithinAt p Y z) (U.open_baseSet.mem_nhds hU)
  have hid : ContinuousWithinAt (fun y : X => y) Y z := continuousWithinAt_id
  rw [FiberBundle.continuousWithinAt_totalSpace] at hid
  have hvec : ContinuousWithinAt (fun y : X => (U y).2) Y z := hid.2
  have hwz := hw z hz
  rw [FiberBundle.continuousWithinAt_totalSpace] at hwz
  have hother : ContinuousWithinAt (fun y : X => (U ⟨y.proj, w y⟩).2) Y z :=
    hwz.2
  have hmul : ContinuousWithinAt (fun y : X => c y • (U y).2) Y z :=
    (hc z hz).smul hvec
  constructor
  · rw [FiberBundle.continuousWithinAt_totalSpace]
    refine ⟨hp.continuousWithinAt, ?_⟩
    change ContinuousWithinAt (fun y => (U (plus y)).2) Y z
    refine (hmul.add hother).congr_of_eventuallyEq_of_mem ?_ hz
    filter_upwards [hnear] with y hy
    let L := U.continuousLinearEquivAt ℝ y.proj hy
    change L (c y • y.snd + w y) = c y • L y.snd + L (w y)
    rw [map_add, map_smul]
  · rw [FiberBundle.continuousWithinAt_totalSpace]
    refine ⟨hp.continuousWithinAt, ?_⟩
    change ContinuousWithinAt (fun y => (U (minus y)).2) Y z
    refine (hmul.sub hother).congr_of_eventuallyEq_of_mem ?_ hz
    filter_upwards [hnear] with y hy
    let L := U.continuousLinearEquivAt ℝ y.proj hy
    change L (c y • y.snd - w y) = c y • L y.snd - L (w y)
    rw [map_sub, map_smul]

/-- The compatible frame identifies the adjoint coordinates pointwise.
This step involves no topological statement about the chosen frame. -/
private theorem frame_compatibility
    (J : ASDAdjoint.Geometry E) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    ∀ (a q : ASDGeometry.Complement G),
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      ∀ (hq : q ∈ T.baseSet) (v : V) (x : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd SU2Model v (J.unitaryFrame a q hq x) =
          J.unitaryFrame a q hq (ASDAdjoint.AdjointFiber.toEnd _ (T.symm q v) x) := by
  let := J.fiberBundle
  let := J.vectorBundle
  intro a q
  let T := trivializationAt V (ASDAdjoint.Fiber E) a
  intro _T hq v x
  let A := J.unitaryFrame a q hq
  let L := T.continuousLinearEquivAt ℝ q hq
  let t := L.symm v
  have htv : L t = v := L.apply_symm_apply v
  have hconj : ASDAdjoint.AdjointFiber.toEnd SU2Model (L t) =
      ASDAdjoint.conjugateInFrame E q A t :=
    J.frame_conjugation a q hq t
  rw [htv] at hconj
  rw [hconj]
  change A (ASDAdjoint.AdjointFiber.toEnd _ t (A.symm (A x))) =
    A (ASDAdjoint.AdjointFiber.toEnd _ t x)
  rw [A.symm_apply_apply]

end BundleCalculations

theorem a_continuous_special_unitary_matrix_in_one_ordinary_adjoint_window_gives_two_continuous_fiber_actions :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let X := ASDWeightedGauge.OriginalTotal E
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∀ (a : P) (O : Set P) (M : P → Matrix2) (g : ∀ q : P, E.Fiber q ≃L[ℂ] E.Fiber q),
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let Y := (fun z : X => z.proj) ⁻¹' O
      IsOpen O → (h : O ⊆ T.baseSet) → ContinuousOn M O →
      (∀ q ∈ O, M q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
      (∀ q, ∀ hq : q ∈ O, ∀ v,
        op (M q) (J.unitaryFrame a q (h hq) v) = J.unitaryFrame a q (h hq) (g q v)) →
      ContinuousOn (fun z : X => (⟨z.proj, g z.proj z.snd⟩ : X)) Y ∧
      ContinuousOn (fun z : X => (⟨z.proj, (g z.proj).symm z.snd⟩ : X)) Y := by
  intro K disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P X op a O M g T Y _hOpen h hM hSU hframe
  let p : X → P := fun z => z.proj
  have hp : Continuous p := FiberBundle.continuous_proj SU2Model E.Fiber
  have hmaps : MapsTo p Y O := fun _ hz => hz
  obtain ⟨s, b, _, haction⟩ :=
    two_fixed_real_linear_reads_recover_the_action_and_inverse_of_every_unitary_gauge_in_any_compatible_frame.{u}
  let c : X → ℝ := fun z => s (M (p z))
  let r : P → V := fun q => b (M q)
  let t : ∀ q : P, ASDAdjoint.Fiber E q := fun q => T.symm q (r q)
  let w : ∀ z : X, E.Fiber z.proj :=
    fun z => ASDAdjoint.AdjointFiber.toEnd _ (t z.proj) z.snd
  have hc : ContinuousOn c Y := by
    have hbase : ContinuousOn (fun q => s (M q)) O :=
      s.continuous.comp_continuousOn hM
    exact hbase.comp hp.continuousOn hmaps
  have hr : ContinuousOn r O :=
    b.continuous.comp_continuousOn hM
  have ht : ContinuousOn (fun q : P =>
      (⟨q, t q⟩ : TotalSpace V (ASDAdjoint.Fiber E))) O :=
    read_section E J a O r h hr
  have hw : ContinuousOn (fun z : X => (⟨z.proj, w z⟩ : X)) Y :=
    evaluate_section E J O t ht
  obtain ⟨hplus, hminus⟩ := combine_actions E Y c w hc hw
  have hvalues (z : X) (hz : z ∈ Y) :
      g z.proj z.snd = c z • z.snd + w z ∧
      (g z.proj).symm z.snd = c z • z.snd - w z := by
    let q := z.proj
    have hq : q ∈ O := hz
    let A := J.unitaryFrame a q (h hq)
    let D : V → (E.Fiber q →L[ℂ] E.Fiber q) :=
      fun v => ASDAdjoint.AdjointFiber.toEnd _ (T.symm q v)
    have hD : ∀ v x, ASDAdjoint.AdjointFiber.toEnd SU2Model v (A x) = A (D v x) :=
      frame_compatibility E J a q (h hq)
    have hg : ∀ x, op (M q) (A x) = A (g q x) := hframe q hq
    obtain ⟨hf, hi⟩ := haction A D hD (M q) (g q) (hSU q hq) hg
    exact ⟨hf z.snd, hi z.snd⟩
  constructor
  · apply hplus.congr
    intro z hz
    exact congrArg (fun v : E.Fiber z.proj => (⟨z.proj, v⟩ : X)) (hvalues z hz).1
  · apply hminus.congr
    intro z hz
    exact congrArg (fun v : E.Fiber z.proj => (⟨z.proj, v⟩ : X)) (hvalues z hz).2

end KnotHolonomy.ProofExecution20261113.OriginalContinuousMatrixInAnAdjointWindowGivesBothContinuousActionsOnTheActualTotalSpace
