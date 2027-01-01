import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01LocalSection
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

def actualScalarDerivativeOnVector (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (f : CapFilledCarrier x d n → ℝ) (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    TangentSpace (modelWithCornersEuclideanHalfSpace 4) p → ℝ := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  exact fun v => tangentSpaceCastModel (modelWithCornersSelf ℝ ℝ) (f p)
    (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ ℝ) f p v)

theorem actualScalarDerivativeOnVector_transport (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (f : CapFilledCarrier x d n → ℝ) (p q : CapFilledCarrier x d n) (h : p = q) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    ∀ v : TangentSpace (modelWithCornersEuclideanHalfSpace 4) p,
      actualScalarDerivativeOnVector x d n hn f q (h ▸ v) =
        actualScalarDerivativeOnVector x d n hn f p v := by
  cases h
  intro v
  rfl

/-- Fixed chart's actual inverse tangent section differentiates that same
chart's boundary height to exactly one. No flow or collar is assumed. -/
theorem actualLocalInwardVector_own_height_unit (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i : ActualBoundaryChartIndex x d n hn) (p : CapFilledCarrier x d n)
    (hp : p ∈ actualBoundaryChartSource x d n hn i) :
    actualScalarDerivativeOnVector x d n hn (actualBoundaryChartHeight x d n hn i) p
      (actualLocalInwardVector x d n hn i p) = 1 := by
  classical
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let e := chartAt (EuclideanHalfSpace 4) i.val.val
  have hpt : e p ∈ e.target := e.map_source hp
  have hps : e.symm (e p) ∈ e.source := e.map_target hpt
  have hc := (mdifferentiable_chart (I := I) i.val.val).comp_symm_deriv hpt
  have hd := (EuclideanSpace.proj (0 : Fin 4)).hasMFDerivAt.comp (e.symm (e p))
    (hasMFDerivAt_extChartAt (I := I) hps)
  have hdm : mfderiv I (modelWithCornersSelf ℝ ℝ) (actualBoundaryChartHeight x d n hn i) (e.symm (e p)) =
      (EuclideanSpace.proj (0 : Fin 4)).comp (mfderiv I I e (e.symm (e p))) := hd.mfderiv
  simp only [actualLocalInwardVector, dif_pos hp]
  rw [actualScalarDerivativeOnVector_transport]
  change actualScalarDerivativeOnVector x d n hn (actualBoundaryChartHeight x d n hn i)
    (e.symm (e p)) ((mfderivWithin I I e.symm e.target (e p)) (modelHalfspaceInwardSection (e p)).snd) = 1
  rw [mfderivWithin_of_mem_nhds (e.open_target.mem_nhds hpt)]
  unfold actualScalarDerivativeOnVector
  rw [hdm]
  change (EuclideanSpace.proj (0 : Fin 4))
    (((mfderiv I I e (e.symm (e p))).comp (mfderiv I I e.symm (e p)))
      (modelHalfspaceInwardSection (e p)).snd) = 1
  rw [hc]
  change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) 0 = 1
  exact Pi.single_eq_same (M := fun _ : Fin 4 => ℝ) (0 : Fin 4) 1
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualLocalInwardVector_own_height_unit
