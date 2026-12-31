import KnotHolonomy.ProofExecution20261113.OriginalASDWeightHasGlobalNormalizedPhysicalCovariantJetBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDCoreEstimatesConstructTheActualClosedLinearization

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002Realizations

universe u v

/-- The V003 regular SOURCE invokes the published B1486 supplier on the original
Raw value and on the very same two end regions. Both reciprocal bounds retain
all covariant orders. -/
def SameOriginalNormalizedWeightExpected : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    S.GeometryConditions → ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e p, p ∈ endRegion e ↔
          ∃ (z : UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉
              Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
        S.EndWeightConditions isR ∧ (∀ p : P, 0 < S.weight p) ∧
        ∃ (hw : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight)
          (hwi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => (S.weight p)⁻¹)),
          let g := S.metricData.metric;
          let Jw := OriginalASDDataToCoulombQuotient.originalRealScalarJet g S.weight hw;
          let Ji := OriginalASDDataToCoulombQuotient.originalRealScalarJet g
            (fun p : P => (S.weight p)⁻¹) hwi;
          ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
            ∀ (p : P)
              (w : Fin (CovariantSobolev.tensorRank 0 j) → TangentSpace (𝓡 4) p),
              (∀ i, g.tensor p (w i) (w i) ≤ 1) →
              ‖(S.weight p)⁻¹ * Jw j p w‖ ≤ C ∧
              ‖S.weight p * Ji j p w‖ ≤ C

theorem regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds :
    SameOriginalNormalizedWeightExpected.{u} := by
  unfold SameOriginalNormalizedWeightExpected
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hGeom isR hRegular endRegion hOpen hRegion
  exact OriginalASDWeightHasGlobalNormalizedPhysicalCovariantJetBounds.the_actual_weight_and_reciprocal_have_all_global_normalized_physical_covariant_bounds
    S hGeom isR hRegular endRegion hOpen hRegion

/-- Exact graph realization already forces density of the same graph's input
core. This does not require a chosen replacement core or a new smooth frame. -/
theorem same_closed_graph_has_dense_exact_transported_core
    {E F X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (SX : Submodule ℝ E) (TY : Submodule ℝ F)
    (IX : X ≃L[ℝ] SX) (IY : Y ≃L[ℝ] TY)
    (L : SX →L[ℝ] TY) (Gin : Set (E × F))
    (hGraph : Set.range (fun z : SX => ((z : E), (L z : F))) = closure Gin) :
    Dense {x : X | ∃ y : Y, ((IX x : E), (IY y : F)) ∈ Gin} := by
  let D : Set SX := {z : SX | ∃ w : TY, ((z : E), (w : F)) ∈ Gin}
  have hGin (w : E × F) (hw : w ∈ Gin) : w.1 ∈ SX ∧ w.2 ∈ TY := by
    have hm : w ∈ Set.range (fun z : SX => ((z : E), (L z : F))) := by
      rw [hGraph]
      exact subset_closure hw
    obtain ⟨z, rfl⟩ := hm
    exact ⟨z.property, (L z).property⟩
  have hImage : (Subtype.val : SX → E) '' D = Prod.fst '' Gin := by
    ext e
    constructor
    · rintro ⟨z, ⟨w, hw⟩, rfl⟩
      exact ⟨((z : E), (w : F)), hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w.1, (hGin w hw).1⟩, ⟨⟨w.2, (hGin w hw).2⟩, hw⟩, rfl⟩
  have hDense : Dense D := by
    intro z
    apply closure_subtype.mpr
    rw [hImage]
    have hz : ((z : E), (L z : F)) ∈ closure Gin := by
      rw [← hGraph]
      exact Set.mem_range_self z
    exact mem_closure_image continuous_fst.continuousAt hz
  have hPre : Dense (IX ⁻¹' D) := hDense.preimage IX.toHomeomorph.isOpenMap
  apply hPre.mono
  rintro x ⟨w, hw⟩
  exact ⟨IY.symm w, by simpa only [IY.apply_symm_apply] using hw⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002Realizations
