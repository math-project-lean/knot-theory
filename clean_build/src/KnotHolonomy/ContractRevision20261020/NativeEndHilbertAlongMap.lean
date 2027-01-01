import KnotHolonomy.ContractRevision20261020.NativeProductEndHilbertConnection
import KnotHolonomy.ContractRevision20261020.NativeOriginalTensorAlongMap

/-! Smoothness of the retained end Hilbert coefficient along actual maps.
The coefficient is the same unitary end-frame readout already used by the
original temporal connection identity.  This version acts on tensors along
maps, so spatial pullbacks need no separately assumed smoothness. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeEndHilbertAlongMap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open NativeEndFrameRegularity NativeEndAdjointConnection NativeProductEndAdjointFrame
open NativeProductEndHilbertConnection NativeCovariantCalculus NativeCurvatureUniqueness
open PositiveWeightSupply NativeEndParameterGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)

/-- The original physical end coefficient, retaining the diagonal and
off-diagonal trace-Hilbert coordinates of the same adjoint endomorphism. -/
def nativeEndHilbertCoefficient (side : Bool) (q : ASDGeometry.Complement G)
    (A : Fiber E q) : SU2HilbertTrace.HilbertSU2 :=
  nativeEndHilbertReadout
    (nativeEndAdjointValue E side q A (EuclideanSpace.basisFun (Fin 2) ℂ 0),
     nativeEndAdjointValue E side q A (EuclideanSpace.basisFun (Fin 2) ℂ 1))

theorem nativeEndHilbertCoefficient_product (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (A : Fiber E (ASDGeometry.endPoint G side p hp)) :
    nativeEndHilbertCoefficient E side (ASDGeometry.endPoint G side p hp) A =
      nativeProductEndHilbertFrame E side p hp A :=
  nativeEndHilbertReadout_value E side p hp A

variable (J : ASDAdjoint.Geometry E)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- The literal endomorphism columns are smooth along every actual
smooth bundle map over a point of the original end. -/
theorem nativeEndAdjointValue_along_contMDiffAt (side : Bool)
    (f : N → ASDGeometry.Complement G) (A : (x : N) → Fiber E (f x))
    (x₀ : N) (hend : (f x₀).val ∈ actualEndOpen G side) (v : SU2Model) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ContMDiffAt I ((𝓡 4).prod 𝓘(ℝ,AdjointModel)) ∞
      (fun x => (⟨f x,A x⟩ : TotalSpace AdjointModel (Fiber E))) x₀ →
    ContMDiffAt I 𝓘(ℝ,SU2Model) ∞
      (fun x => nativeEndAdjointValue E side (f x) (A x) v) x₀ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI := originalSmoothBundle E
  letI := endTrivialization_memAtlas E side
  intro hA
  have hf : ContMDiffAt I (𝓡 4) ∞ f x₀ := (Bundle.contMDiffAt_totalSpace.mp hA).1
  obtain ⟨s,hs,hsv⟩ := exists_globalEndFrameConstant E side (f x₀) hend v
  have hEnd : ContMDiffAt I ((𝓡 4).prod 𝓘(ℝ,SU2Model →L[ℝ] SU2Model)) ∞
      (fun x => (⟨f x,(AdjointFiber.toEnd _ (A x)).restrictScalars ℝ⟩ :
        TotalSpace (SU2Model →L[ℝ] SU2Model)
          (fun q => E.Fiber q →L[ℝ] E.Fiber q))) x₀ :=
    (J.inclusion_smooth _).comp x₀ hA
  have hsmap : ContMDiffAt I ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun x => (⟨f x,s (f x)⟩ : TotalSpace SU2Model E.Fiber)) x₀ :=
    (hs (f x₀)).comp x₀ hf
  have hvalue := hEnd.clm_bundle_apply hsmap
  have hb : (⟨f x₀,AdjointFiber.toEnd _ (A x₀) (s (f x₀))⟩ :
      TotalSpace SU2Model E.Fiber) ∈ (endTrivialization E side).source :=
    (endTrivialization E side).mem_source.mpr (endOpen_mem_endTrivialization E side _ hend)
  have hc := ((endTrivialization E side).contMDiffAt_iff
    (f := fun x => (⟨f x,AdjointFiber.toEnd _ (A x) (s (f x))⟩ :
      TotalSpace SU2Model E.Fiber)) (x₀ := x₀) hb).mp hvalue
  apply hc.2.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt hsv,
    hf.continuousAt ((physicalEndOpen G side).isOpen.mem_nhds hend)] with x hx hxend
  rw [endTrivialization_apply E side (f x)]
  rw [← hx]
  exact nativeEndAdjointValue_action E side (f x) hxend (A x) (s (f x))

/-- The SAME Hilbert readout is smooth along the same actual bundle map. -/
theorem nativeEndHilbertCoefficient_along_contMDiffAt (side : Bool)
    (f : N → ASDGeometry.Complement G) (A : (x : N) → Fiber E (f x))
    (x₀ : N) (hend : (f x₀).val ∈ actualEndOpen G side) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ContMDiffAt I ((𝓡 4).prod 𝓘(ℝ,AdjointModel)) ∞
      (fun x => (⟨f x,A x⟩ : TotalSpace AdjointModel (Fiber E))) x₀ →
    ContMDiffAt I 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
      (fun x => nativeEndHilbertCoefficient E side (f x) (A x)) x₀ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hA
  have h0 := nativeEndAdjointValue_along_contMDiffAt E J side f A x₀ hend
    (EuclideanSpace.basisFun (Fin 2) ℂ 0) hA
  have h1 := nativeEndAdjointValue_along_contMDiffAt E J side f A x₀ hend
    (EuclideanSpace.basisFun (Fin 2) ℂ 1) hA
  exact nativeEndHilbertReadout.contMDiffAt.comp x₀ (h0.prodMk_space h1)

/-- Original smooth tensors supply smooth actual end coefficients along
the same smooth map and the same tangent vectors. -/
theorem nativeEndTensorCoefficient_along_contMDiffAt {r : ℕ} (side : Bool)
    (T : CovariantTensor E r) (f : N → ASDGeometry.Complement G)
    (X : Fin r → (x : N) → TangentSpace (𝓡 4) (f x))
    (x₀ : N) (hend : (f x₀).val ∈ actualEndOpen G side) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    SmoothTensor AdjointModel T → ContMDiffAt I (𝓡 4) ∞ f x₀ →
    (∀ j, ContMDiffAt I (𝓡 4).tangent ∞
      (fun x => (⟨f x,X j x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) x₀) →
    ContMDiffAt I 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
      (fun x => nativeEndHilbertCoefficient E side (f x) (T (f x) (fun j => X j x))) x₀ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hT hf hX
  exact nativeEndHilbertCoefficient_along_contMDiffAt E J side f
    (fun x => T (f x) (fun j => X j x)) x₀ hend
    (smoothTensor_along_contMDiffAt AdjointModel T hT f x₀ hf X hX)

#print axioms nativeEndHilbertCoefficient_along_contMDiffAt
#print axioms nativeEndTensorCoefficient_along_contMDiffAt

end KnotHolonomy.ContractRevision20261020.NativeEndHilbertAlongMap
