import BoundaryDensityRegular
import BoundaryDensityCoordinateMeasure
import Lean.Util.CollectAxioms

/-! The physical original patched measure in every retained regular chart.
All density and derivative premises are discharged from the original metric. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Function MeasureTheory Manifold
open scoped Topology ENNReal Manifold ContDiff

namespace P038.BoundaryDensity
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryI01Atlas
local notation "E3" => BoundaryI01Atlas.E3

def regularDensity (K : Representative) (nu : ℝ) (p : Complement K) (x : E3) : ℝ :=
  Real.sqrt (Matrix.det (fun i j => BoundaryOriginalMetric.tensor K nu p x
    (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)))

theorem regularDensity_continuousOn (K : Representative) (nu : ℝ) (p : Complement K) :
    ContinuousOn (regularDensity K nu p) (regularChart K p).target := by
  have hg : ContinuousOn (fun x => (fun i j => BoundaryOriginalMetric.tensor K nu p x
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)))
      (regularChart K p).target := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (BoundaryOriginalMetric.evaluation_smooth K nu p _ _).continuousOn
  exact Real.continuous_sqrt.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn hg)

theorem nativeComplementCoordinates_measurableEmbedding (K : Representative) (z₀ : Circle) :
    MeasurableEmbedding (nativeComplementCoordinates K z₀) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph.measurableEmbedding.comp
    (complementCoordinates_measurableEmbedding K z₀)

theorem regularDensity_coordinates_map (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) :
    Measure.map (regularCoordinates K z₀ p)
      ((volume.withDensity (fun x => ENNReal.ofReal (regularDensity K nu p x))).restrict
        (regularChart K p).target) =
      (volume.withDensity (nativeCoordinateDensity K nu z₀)).restrict
        (regularCoordinates K z₀ p '' (regularChart K p).target) := by
  let U := (regularChart K p).target
  let sigma := fun x => (nativeCoordinateDensity K nu z₀ x).toReal
  have hs : Measurable sigma := (nativeCoordinateDensity_measurable K nu z₀).ennreal_toReal
  have hi : InjOn (regularCoordinates K z₀ p) U := by
    intro x hx y hy he
    apply rawRegularCoordinates_injOn K z₀ p hx hy
    exact coordinateEuclideanEquiv.symm.injective he
  have hj (x : E3) (hx : x ∈ U) : regularDensity K nu p x =
      |(regularCoordinateDerivative K z₀ p x).det| * sigma (regularCoordinates K z₀ p x) := by
    have hv := nativeCoordinateDensity_at K nu z₀ ((regularChart K p).symm x)
    have he : sigma (regularCoordinates K z₀ p x) =
        Real.sqrt (patchedConeCoordinateGram K nu z₀ ((regularChart K p).symm x)).det := by
      change (nativeCoordinateDensity K nu z₀
        (nativeComplementCoordinates K z₀ ((regularChart K p).symm x))).toReal = _
      rw [hv, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    rw [he]
    exact regularGram_jacobian K nu z₀ p x
  have hm := density_map_of_jacobian U (regularChart K p).open_target.measurableSet
    (regularCoordinates K z₀ p) (regularCoordinateDerivative K z₀ p)
    (fun x hx => (regularCoordinates_hasFDerivAt K z₀ p x hx).hasFDerivWithinAt)
    hi (regularDensity K nu p) sigma
    ((regularDensity_continuousOn K nu p).aemeasurable (regularChart K p).open_target.measurableSet)
    hs.aemeasurable.restrict hj
  have hd : (fun x => ENNReal.ofReal (sigma x)) = nativeCoordinateDensity K nu z₀ := by
    funext x
    exact ENNReal.ofReal_toReal (nativeCoordinateDensity_ne_top K nu z₀ x)
  rw [hd] at hm
  exact hm

theorem regularProjection_originalMeasure (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) :
    Measure.map ((regularChart K p).symm : E3 → Complement K)
      ((volume.withDensity (fun x => ENNReal.ofReal (regularDensity K nu p x))).restrict
        (regularChart K p).target) =
      (patchedConeMeasure K nu).restrict (regularChart K p).source := by
  let eta := (volume.withDensity (fun x => ENNReal.ofReal (regularDensity K nu p x))).restrict
    (regularChart K p).target
  let c := nativeComplementCoordinates K z₀
  have hc := nativeComplementCoordinates_measurableEmbedding K z₀
  have he : AEMeasurable ((regularChart K p).symm : E3 → Complement K) eta :=
    (regularChart K p).continuousOn_symm.aemeasurable (regularChart K p).open_target.measurableSet
  apply hc.map_injective
  rw [AEMeasurable.map_map_of_aemeasurable hc.measurable.aemeasurable he]
  change Measure.map (regularCoordinates K z₀ p) eta = _
  rw [regularDensity_coordinates_map]
  have hImage : regularCoordinates K z₀ p '' (regularChart K p).target =
      c '' (regularChart K p).source := by
    have hi : (regularChart K p).symm '' (regularChart K p).target =
        (regularChart K p).source := (regularChart K p).symm.image_source_eq_target
    change (c ∘ (regularChart K p).symm) '' (regularChart K p).target = _
    rw [Set.image_comp, hi]
  rw [hImage, ← patchedCone_nativeCoordinate_measure K nu z₀]
  rw [hc.restrict_map, Set.preimage_image_eq _ hc.injective]

#print axioms regularProjection_originalMeasure

end P038.BoundaryDensity
