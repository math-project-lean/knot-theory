import KnotHolonomy.ContractRevision20261021.DomainSubmodules
import KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
import KnotHolonomy.ContractRevision20261021.VariationAlgebra

/-!
The literal E21 native core graph and its literal closure are real
submodules. Every graph witness is assembled in the E21 carriers.
The same resulting alternating form is used for exterior representation
and the self-dual output; the same physical scalar weight is retained.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.GraphSubmodules
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261021.DomainSubmodules
open KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
open KnotHolonomy.ContractRevision20261021.VariationAlgebra
universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)
  (g : ASDGeometry.Metric G) (mu : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (m : ℕ) (phi : ASDGeometry.Complement G → ℝ)

theorem revisedNativeCoreGraph_zero (a : ASDAdjoint.CovariantTensor E 1) :
    (0 : KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSpace mu m × KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m) ∈
      KnotHolonomy.ContractRevision20261021.ASDLinearization.CoreGraph E J atlas g mu Aref Dref m phi a := by
  refine ⟨revisedOrbifoldCoreZero E atlas J g mu Aref.val.val Dref 1 m,
    revisedSobolevZero E atlas J g mu Aref.val.val Dref 0 (m - 1),
    revisedSobolevZero E atlas J g mu Aref.val.val Dref 2 (m - 1),
    0, 0, (0 : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.TwoForm E), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (revisedJetMap_zero E atlas J g mu Aref.val.val Dref 1 m).symm
  · rfl
  · exact subset_closure (revisedTargetCoreSet_zero E J atlas g mu Aref Dref m)
  · exact revisedPhysicalRealization_zero E atlas J g mu Aref.val.val Dref 0 (m - 1) phi
  · exact revisedPhysicalRealization_zero E atlas J g mu Aref.val.val Dref 2 (m - 1) phi
  · unfold KnotHolonomy.ContractRevision20261021.ASDLinearization.ExteriorDerivativeRepresents
    rw [revisedPhysicalVariation_zero]
    exact Filter.Eventually.of_forall (fun q X Y s => by
      simp [KnotHolonomy.ContractRevision20261021.VariationAlgebra.nativeCovariantAction_zero_input, ASDAdjoint.AdjointFiber.toEnd])
  · rw [revisedPhysicalVariation_zero]
    exact Filter.Eventually.of_forall (fun q s => by
      simp [KnotHolonomy.ContractRevision20261021.VariationAlgebra.nativeNegativeCodifferentialAction_zero_input, ASDAdjoint.AdjointFiber.toEnd])
  · rw [KnotHolonomy.ContractRevision20261021.VariationAlgebra.nativeSelfDualPart_zero E g]
    exact Filter.Eventually.of_forall (fun _ => rfl)

/-- Actual addition of original core graph witnesses. The scalar and
self-dual output representatives are the same literal sums throughout. -/
theorem revisedNativeCoreGraph_add
    (hphi : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ phi)
    (a : ASDAdjoint.CovariantTensor E 1)
    {v w : KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSpace mu m × KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m}
    (hv : v ∈ KnotHolonomy.ContractRevision20261021.ASDLinearization.CoreGraph E J atlas g mu Aref Dref m phi a)
    (hw : w ∈ KnotHolonomy.ContractRevision20261021.ASDLinearization.CoreGraph E J atlas g mu Aref Dref m phi a) :
    v + w ∈ KnotHolonomy.ContractRevision20261021.ASDLinearization.CoreGraph E J atlas g mu Aref Dref m phi a := by
  obtain ⟨b, u0, u2, r0, r2, F, hb, hu, ht, hr0, hr2, hF, htrace, hself⟩ := hv
  obtain ⟨c, v0, v2, s0, s2, H, hc, hvout, hvt, hs0, hs2, hH, htrace', hself'⟩ := hw
  have hbs := revisedPhysicalVariation_smooth E J g Aref Dref atlas mu m phi hphi b
  have hcs := revisedPhysicalVariation_smooth E J g Aref Dref atlas mu m phi hphi c
  refine ⟨revisedOrbifoldCoreAdd E atlas J g mu Aref.val.val Dref 1 m b c,
    revisedSobolevAdd E atlas J g mu Aref.val.val Dref 0 (m - 1) u0 v0,
    revisedSobolevAdd E atlas J g mu Aref.val.val Dref 2 (m - 1) u2 v2,
    (fun q => r0 q + s0 q), (fun q => r2 q + s2 q), (fun q => F q + H q),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change v.1 + w.1 = _
    rw [revisedJetMap_add, hb, hc]
  · change v.2 + w.2 = _
    rw [hu, hvout]
    rfl
  · exact (revisedTargetSubmodule E J atlas g mu Aref Dref m).add_mem ht hvt
  · exact revisedPhysicalRealization_add E atlas J g mu Aref.val.val Dref
      0 (m - 1) phi u0 v0 r0 s0 hr0 hs0
  · exact revisedPhysicalRealization_add E atlas J g mu Aref.val.val Dref
      2 (m - 1) phi u2 v2 r2 s2 hr2 hs2
  · rw [revisedPhysicalVariation_add]
    exact nativeExteriorDerivativeRepresents_add_input E J g Aref Dref mu a
      (KnotHolonomy.ContractRevision20261021.ASDLinearization.physicalVariation E J atlas g mu Aref Dref m phi b)
      (KnotHolonomy.ContractRevision20261021.ASDLinearization.physicalVariation E J atlas g mu Aref Dref m phi c)
      hbs hcs F H hF hH
  · filter_upwards [htrace, htrace'] with q hbq hcq
    intro s
    rw [revisedPhysicalVariation_add,
      nativeNegativeCodifferentialAction_add_input E J g Aref Dref a
        (KnotHolonomy.ContractRevision20261021.ASDLinearization.physicalVariation E J atlas g mu Aref Dref m phi b)
        (KnotHolonomy.ContractRevision20261021.ASDLinearization.physicalVariation E J atlas g mu Aref Dref m phi c) hbs hcs]
    simp only [ContinuousMultilinearMap.add_apply, nativeAdjointToEnd_add_apply, hbq, hcq]
  · filter_upwards [hself, hself'] with q hbq hcq
    simp only [nativeSelfDualPart_add, ContinuousAlternatingMap.toContinuousMultilinearMap_add,
      hbq, hcq]

theorem revisedNativeCoreGraph_smul
    (hphi : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ phi)
    (a : ASDAdjoint.CovariantTensor E 1) (c : ℝ)
    {v : KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSpace mu m × KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m}
    (hv : v ∈ KnotHolonomy.ContractRevision20261021.ASDLinearization.CoreGraph E J atlas g mu Aref Dref m phi a) :
    c • v ∈ KnotHolonomy.ContractRevision20261021.ASDLinearization.CoreGraph E J atlas g mu Aref Dref m phi a := by
  obtain ⟨b, u0, u2, r0, r2, F, hb, hu, ht, hr0, hr2, hF, htrace, hself⟩ := hv
  have hbs := revisedPhysicalVariation_smooth E J g Aref Dref atlas mu m phi hphi b
  refine ⟨revisedOrbifoldCoreSmul E atlas J g mu Aref.val.val Dref 1 m c b,
    revisedSobolevSmul E atlas J g mu Aref.val.val Dref 0 (m - 1) c u0,
    revisedSobolevSmul E atlas J g mu Aref.val.val Dref 2 (m - 1) c u2,
    (fun q => c • r0 q), (fun q => c • r2 q), (fun q => c • F q),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change c • v.1 = _
    rw [revisedJetMap_smul, hb]
  · change c • v.2 = _
    rw [hu]
    rfl
  · exact (revisedTargetSubmodule E J atlas g mu Aref Dref m).smul_mem c ht
  · exact revisedPhysicalRealization_smul E atlas J g mu Aref.val.val Dref
      0 (m - 1) phi c u0 r0 hr0
  · exact revisedPhysicalRealization_smul E atlas J g mu Aref.val.val Dref
      2 (m - 1) phi c u2 r2 hr2
  · rw [revisedPhysicalVariation_smul]
    exact nativeExteriorDerivativeRepresents_smul_input E J g Aref Dref mu a
      (KnotHolonomy.ContractRevision20261021.ASDLinearization.physicalVariation E J atlas g mu Aref Dref m phi b)
      hbs c F hF
  · filter_upwards [htrace] with q hbq
    intro s
    rw [revisedPhysicalVariation_smul,
      nativeNegativeCodifferentialAction_smul_input E J g Aref Dref a
        (KnotHolonomy.ContractRevision20261021.ASDLinearization.physicalVariation E J atlas g mu Aref Dref m phi b) hbs c]
    simp only [ContinuousMultilinearMap.smul_apply, nativeAdjointToEnd_smul_apply, hbq]
  · filter_upwards [hself] with q hbq
    have hsd := congrFun (nativeSelfDualPart_scalar G g E (fun _ => c) F) q
    rw [hsd, ContinuousAlternatingMap.toContinuousMultilinearMap_smul, hbq]

/-- The carrier is the literal E21 CoreGraph. Its laws use the
actual graph witnesses above, not a span or an assumed operator. -/
def revisedNativeCoreGraphSubmodule
    (hphi : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ phi)
    (a : ASDAdjoint.CovariantTensor E 1) :
    Submodule ℝ (KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSpace mu m × KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m) where
  carrier := KnotHolonomy.ContractRevision20261021.ASDLinearization.CoreGraph E J atlas g mu Aref Dref m phi a
  zero_mem' := revisedNativeCoreGraph_zero E J atlas g mu Aref Dref m phi a
  add_mem' := revisedNativeCoreGraph_add E J atlas g mu Aref Dref m phi hphi a
  smul_mem' := revisedNativeCoreGraph_smul E J atlas g mu Aref Dref m phi hphi a

theorem revisedNativeCoreGraphSubmodule_carrier
    (hphi : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ phi)
    (a : ASDAdjoint.CovariantTensor E 1) :
    (revisedNativeCoreGraphSubmodule E J atlas g mu Aref Dref m phi hphi a :
      Set (KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSpace mu m × KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m)) =
    KnotHolonomy.ContractRevision20261021.ASDLinearization.CoreGraph E J atlas g mu Aref Dref m phi a := rfl

/-- The exact E21 canonical graph closure is consequently a
closed real submodule, with its original source and target ambient norms. -/
def revisedNativeClosedGraphSubmodule
    (hphi : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ phi)
    (a : ASDAdjoint.CovariantTensor E 1) :
    Submodule ℝ (KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSpace mu m × KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m) :=
  (revisedNativeCoreGraphSubmodule E J atlas g mu Aref Dref m phi hphi a).topologicalClosure

theorem revisedNativeClosedGraphSubmodule_carrier
    (hphi : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ phi)
    (a : ASDAdjoint.CovariantTensor E 1) :
    (revisedNativeClosedGraphSubmodule E J atlas g mu Aref Dref m phi hphi a :
      Set (KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSpace mu m × KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m)) =
    KnotHolonomy.ContractRevision20261021.ASDLinearization.ClosedGraph E J atlas g mu Aref Dref m phi a := rfl

theorem revisedNativeClosedGraphSubmodule_isClosed
    (hphi : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ phi)
    (a : ASDAdjoint.CovariantTensor E 1) :
    IsClosed (revisedNativeClosedGraphSubmodule E J atlas g mu Aref Dref m phi hphi a :
      Set (KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSpace mu m × KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m)) :=
  isClosed_closure


#print axioms revisedNativeCoreGraph_zero
#print axioms revisedNativeCoreGraph_add
#print axioms revisedNativeCoreGraph_smul
#print axioms revisedNativeCoreGraphSubmodule_carrier
#print axioms revisedNativeClosedGraphSubmodule_carrier
#print axioms revisedNativeClosedGraphSubmodule_isClosed

end KnotHolonomy.ContractRevision20261021.GraphSubmodules
