import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open scoped Classical
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 45000
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.BoundaryTransport
open B2853ActualLoopImageCutoffs
set_option maxHeartbeats 261000000
set_option maxRecDepth 77000
set_option synthInstance.maxHeartbeats 3100000
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.GaugeGeometry
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private originalWholeLoopImage_isCompact originalWholeLoopImage_inside_frame from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy
set_option maxHeartbeats 313000000
set_option maxRecDepth 91000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneBufferedPlateauReadsTheActualFixedPhysicalAtomAndEveryNearbyUnscaledTransport

universe u

variable {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}

/-- Keep the outer cutoff. The support of the inner one certifies that
the compact set is inside the interior of the outer level set. -/
private theorem open_plateau_in
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S) (D : Set (P S)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    IsOpen D →
    originalWholeLoopImage S X ⊆ D →
    ∃ f : P S → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f ∧
      tsupport f ⊆ D ∧
      originalWholeLoopImage S X ⊆ D ∩ interior {q | f q = 1} := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro hD hImage
  obtain ⟨f, g, _, _, hf, _, hfD, hgD, hg⟩ :=
    the_whole_actual_compact_loop_image_has_two_nested_smooth_cutoffs
      S.completion (originalWholeLoopImage S X) D
      (originalWholeLoopImage_isCompact S X) hD hImage
  refine ⟨f, hf, hfD, ?_⟩
  intro q hq
  have hgq : g q = 1 := hg q hq
  have hSupport : q ∈ Function.support g := by
    rw [Function.mem_support, hgq]
    exact one_ne_zero
  exact hgD (subset_closure hSupport)

/-- The second application places the entire closed support of ψ in
the first plateau, while leaving an open set of admissible paths. -/
private theorem buffered_open_set
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let D := complementFrameDomain E X.frameChart
    ∃ (W : Set (P S)) (θ ψ : P S → ℝ),
      IsOpen W ∧
      originalWholeLoopImage S X ⊆ W ∧
      W ⊆ D ∧
      (∀ j, ASDConfiguration.SmoothSection E (cutColumn E X.frameChart θ j)) ∧
      (∀ q ∈ W, θ =ᶠ[𝓝 q] (fun _ => 1)) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ψ ∧
      tsupport ψ ⊆ D ∩ interior {q | θ q = 1} ∧
      ∀ q ∈ W, ψ q = 1 := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro E D
  have hD : IsOpen D := complementFrameDomain_open E X.frameChart
  obtain ⟨θ, hθ, hθD, hL⟩ :=
    open_plateau_in S X D hD (originalWholeLoopImage_inside_frame S X)
  let V := D ∩ interior {q | θ q = 1}
  have hV : IsOpen V := hD.inter isOpen_interior
  obtain ⟨ψ, hψ, hψV, hImage⟩ := open_plateau_in S X V hV hL
  let W := V ∩ interior {q | ψ q = 1}
  have hW : IsOpen W := hV.inter isOpen_interior
  have hFrame : W ⊆ D := fun _ hq => hq.1.1
  have hCols :=
    original_normalized_cut_column_smooth E X.frameChart θ hθ hθD
  have hGerm : ∀ q ∈ W, θ =ᶠ[𝓝 q] (fun _ => 1) := by
    intro q hq
    have hLevel : q ∈ interior {p | θ p = 1} := hq.1.2
    filter_upwards [isOpen_interior.mem_nhds hLevel] with p hp
    have hEq : p ∈ {y | θ y = 1} := interior_subset hp
    exact hEq
  have hOne : ∀ q ∈ W, ψ q = 1 := by
    intro q hq
    have hLevel : q ∈ interior {p | ψ p = 1} := hq.2
    have hEq : q ∈ {y | ψ y = 1} := interior_subset hLevel
    exact hEq
  exact ⟨W, θ, ψ, hW, hImage, hFrame, hCols, hGerm, hψ, hψV, hOne⟩

/-- Evaluate the fixed physical two-form in this specific frame.
The chart proof only needs the restrictions to the original loop image. -/
private theorem read_in_buffered_frame
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S)
    (θ ψ : P S → ℝ)
    (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (T : ASDClosedGraph.TwoForm S.bundle)
    (hT : fixedPhysicalAtomRead S X A T) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let F := plateauMatrix E X.frameChart θ ψ A
    let c := extChartAt (𝓡 4) X.baseChart
    (∀ j, ASDConfiguration.SmoothSection E (cutColumn E X.frameChart θ j)) →
    (∀ q ∈ originalWholeLoopImage S X, θ =ᶠ[𝓝 q] (fun _ => 1)) →
    (∀ q ∈ originalWholeLoopImage S X, ψ q = 1) →
    ∀ (hLie : ∀ q v, F q v ∈ su2)
      (hF : ContMDiff (𝓡 4).tangent 𝓘(ℝ,Matrix2) ∞
        (fun z : TangentBundle (𝓡 4) (P S) => F z.proj z.snd)),
    let H := fun (q : P S) i =>
      curveHolonomy (𝓡 4) F hLie hF
        (fun t => X.Q i (c q,t)) (X.smoothSlices i (c q))
    T = localBodyAtom S X.ζ X.η
      (fun q => (normalizedActualAdjointFrame E X.frameChart q).symm (X.Φ (H q))) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro E F c hCols hθ hψ hLie hF H
  let C : ActualAtomTransportChart S X A :=
    { frame := X.frameChart
      χ := θ
      ψ := ψ
      colSmooth := hCols
      hLie := hLie
      connectionSmooth := hF
      basepoints := X.actualOutput_in_normalizing_chart
      actualLoopPlateau := fun q hq =>
        ⟨originalWholeLoopImage_inside_frame S X hq, hθ q hq, hψ q hq⟩ }
  exact same_fixed_physical_atom_read_descends_from_every_actual_transport_chart
    S X A T hT C

/-- Identify the time extension at every point of the closed interval,
including both endpoints, before changing the right side of the ODE. -/
private theorem transport_on_open_plateau
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S)
    (W : Set (P S))
    (θ ψ : P S → ℝ)
    (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (i : Fin X.arity) (z : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let F := plateauMatrix E X.frameChart θ ψ A
    let I₀ := Icc (0 : ℝ) 1
    let γ := fun t => X.Q i (z,t)
    let R := fun t => cutColumnMatrix E X.frameChart θ A (γ t)
      (realCurveTangent (𝓡 4) γ t)
    ∀ (hF : ContMDiff (𝓡 4).tangent 𝓘(ℝ,Matrix2) ∞
      (fun p : TangentBundle (𝓡 4) (P S) => F p.proj p.snd)),
    (∀ q v, ψ q = 1 → F q v = cutColumnMatrix E X.frameChart θ A q v) →
    (∀ q ∈ W, ψ q = 1) →
    MapsTo γ I₀ W →
    let B := curveCoefficientPath (𝓡 4) F hF γ (X.smoothSlices i z)
    ∀ hB : ∀ t, B t ∈ su2,
    let U := nonflatMatrixTransport B hB
    U 0 = 1 ∧ ∀ r ∈ I₀, U r ∈ SU2 ∧
      HasDerivWithinAt U (-(R r * U r)) I₀ r := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro E F I₀ γ R hF hRead hOne hMaps B hB U
  have hCoeff : ∀ r ∈ I₀, matrixTimeExtend B r = R r := by
    intro r hr
    let s : ↥(Icc (0 : ℝ) 1) := ⟨r, hr⟩
    have hψ : ψ (γ r) = 1 := hOne (γ r) (hMaps hr)
    calc
      matrixTimeExtend B r = B s := matrixTimeExtend_coe B s
      _ = F (γ r) (realCurveTangent (𝓡 4) γ r) :=
        curveCoefficientPath_apply (𝓡 4) F hF γ (X.smoothSlices i z) s
      _ = R r := hRead (γ r) (realCurveTangent (𝓡 4) γ r) hψ
  refine ⟨nonflatMatrixTransport_initial B hB, ?_⟩
  intro r hr
  refine ⟨nonflatMatrixTransport_mem_SU2 B hB hr, ?_⟩
  have hODE := nonflatMatrixTransport_hasDerivWithinAt B hB hr
  rw [hCoeff r hr] at hODE
  exact hODE

theorem one_open_plateau_before_the_connection_supplies_the_original_atom_and_the_actual_uncorrected_paths :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let c := extChartAt (𝓡 4) X.baseChart
    let I₀ := Icc (0 : ℝ) 1
    let γ := fun (i : Fin X.arity) (z : Model 4) (r : ℝ) => X.Q i (z,r)
    ∃ (W : Set (P S)) (θ : P S → ℝ),
      IsOpen W ∧ originalWholeLoopImage S X ⊆ W ∧ W ⊆ complementFrameDomain E X.frameChart ∧
      (∀ j, ASDConfiguration.SmoothSection E (cutColumn E X.frameChart θ j)) ∧
      (∀ q ∈ W, θ =ᶠ[𝓝 q] (fun _ => 1)) ∧
      ∀ (A : ASDConfiguration.SmoothSU2Connection E) (T : ASDClosedGraph.TwoForm E),
      fixedPhysicalAtomRead S X A T →
      let R := fun i z r => cutColumnMatrix E X.frameChart θ A (γ i z r)
        (realCurveTangent (𝓡 4) (γ i z) r)
      ∃ (H : P S → Fin X.arity → SU2) (U : Fin X.arity → Model 4 → ℝ → Matrix2),
        T = localBodyAtom S X.ζ X.η
          (fun q => (normalizedActualAdjointFrame E X.frameChart q).symm (X.Φ (H q))) ∧
        (∀ q i, U i (c q) 1 = (H q i : Matrix2)) ∧
        ∀ i z, MapsTo (γ i z) I₀ W →
          U i z 0 = 1 ∧ ∀ r ∈ I₀, U i z r ∈ SU2 ∧
            HasDerivWithinAt (U i z) (-(R i z r * U i z r)) I₀ r := by
  intro Knot disk ν omega S X E c I₀ γ
  let := S.completion.ambientT2
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  obtain ⟨W, θ, ψ, hW, hImage, hFrame, hCols, hGerm, hψ, hSupp, hOne⟩ :=
    buffered_open_set S X
  refine ⟨W, θ, hW, hImage, hFrame, hCols, hGerm, ?_⟩
  intro A T hT R
  obtain ⟨hLie, hF, hRead⟩ :=
    the_actual_native_su2_curve_coefficient_has_a_smooth_cutoff_extension
      E X.frameChart θ ψ A hCols hψ hSupp
  let F := plateauMatrix E X.frameChart θ ψ A
  let B := fun (i : Fin X.arity) (z : Model 4) =>
    curveCoefficientPath (𝓡 4) F hF (γ i z) (X.smoothSlices i z)
  have hB : ∀ i z t, B i z t ∈ su2 := by
    intro i z t
    exact hLie (γ i z t) (realCurveTangent (𝓡 4) (γ i z) t)
  let U := fun i z => nonflatMatrixTransport (B i z) (hB i z)
  let H := fun (q : P S) (i : Fin X.arity) =>
    curveHolonomy (𝓡 4) F hLie hF (γ i (c q)) (X.smoothSlices i (c q))
  have hAtom : T = localBodyAtom S X.ζ X.η
      (fun q => (normalizedActualAdjointFrame E X.frameChart q).symm (X.Φ (H q))) :=
    read_in_buffered_frame S X θ ψ A T hT hCols
      (fun q hq => hGerm q (hImage hq))
      (fun q hq => hOne q (hImage hq))
      hLie hF
  have hEnd : ∀ q i, U i (c q) 1 = (H q i : Matrix2) := by
    intro q i
    rfl
  refine ⟨H, U, hAtom, hEnd, ?_⟩
  intro i z hMaps
  exact transport_on_open_plateau S X W θ ψ A i z hF hRead hOne hMaps (hB i z)

end KnotHolonomy.ProofExecution20261113.OriginalOneBufferedPlateauReadsTheActualFixedPhysicalAtomAndEveryNearbyUnscaledTransport
