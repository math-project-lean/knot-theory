import KnotHolonomy.ProofExecution20261020.Task0505MeridionalL2PeriodZero

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace ENNReal
open Set Topology Filter Manifold Bundle MeasureTheory
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Handoff20261011.BirthOriginalCompactPhysicalCore
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.ProofExecution20261020
open private actualEnergy polarAngularEnergy longitudinalRadialEnergy
  exists_finite_longitude polarAngularEnergy_eq_ofReal_integral radial_energy_contradiction
  actualEnergy_nonneg actualEnergy_continuous compact_angular_energy_integrable
  positiveLoop_integral_eq_haar probability_integral_sq_le parameterMeasure_isProbability from
  KnotHolonomy.ProofExecution20261020.Task0505MeridionalL2PeriodZero
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalFiniteConeEnergySelectsSmallMeridianAverages

theorem finite_cone_energy_selects_a_fixed_longitude_with_arbitrarily_small_scaled_angular_energy :
  ∀ (K : Representative) (nu : ℝ) (z₀ : Circle)
    (B : ComplementOriginalSmoothOneForms K), 0 < nu →
    NativeMemL2 K nu z₀ (smoothNativeField K (originalPhysicalExtended K B)) →
    ∀ R : ℝ, 0 < R → R ≤ collarBaseRadius K →
    ∃ s : Circle, ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℝ) (hr : 0 < r) (hle : r ≤ collarBaseRadius K), r < R ∧
        r ^ 2 * (∫ z : TubeAngle, ‖fieldCoordinates K nu z₀
         (smoothNativeField K (originalPhysicalExtended K B))
         (radialMeridianCircleMap K r hr (hle.trans_lt (collarBaseRadius_lt_tube K)) s
           (AddCircle.homeomorphCircle' z))‖ ^ 2 ∂AddCircle.haarAddCircle) < ε := by
  intro K nu z₀ B hnu hB R hR hbase
  obtain ⟨s, hs⟩ := exists_finite_longitude K hnu z₀ B hB R
    (hbase.trans (collarBaseRadius_lt_inner K).le)
  refine ⟨AddCircle.homeomorphCircle' s, ?_⟩
  intro ε hε
  by_contra hfail
  let d := tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s) / nu
  have hd : 0 < d := div_pos (tubeLongitudinalSpeed_pos K _) hnu
  let c := ε * d
  have hc : 0 < c := mul_pos hε hd
  apply radial_energy_contradiction K R hR (hbase.trans_lt (collarBaseRadius_lt_tube K)) c hc
    (fun r => ENNReal.ofReal (r : ℝ) * ENNReal.ofReal d *
      polarAngularEnergy K nu z₀ B s r) hs
  intro r hrR
  let M : ℝ := ∫ z : TubeAngle, actualEnergy K nu z₀ B
    (radialMeridianCircleMap K (r : ℝ) r.property.1 r.property.2
      (AddCircle.homeomorphCircle' s) (AddCircle.homeomorphCircle' z))
    ∂AddCircle.haarAddCircle
  have hlower : ε ≤ (r : ℝ)^2 * M := by
    exact le_of_not_gt fun hlt =>
      hfail ⟨(r : ℝ), r.property.1, hrR.le.trans hbase, hrR, hlt⟩
  have hw : c * (r : ℝ)⁻¹ ≤ (r : ℝ) * d * M := by
    apply (mul_le_mul_iff_left₀ r.property.1).mp
    calc
      (c * (r : ℝ)⁻¹) * (r : ℝ) = c := by
        rw [mul_assoc, inv_mul_cancel₀ r.property.1.ne', mul_one]
      _ ≤ ((r : ℝ)^2 * M) * d := mul_le_mul_of_nonneg_right hlower hd.le
      _ = ((r : ℝ) * d * M) * (r : ℝ) := by ring
  have hM : ENNReal.ofReal M = polarAngularEnergy K nu z₀ B s r :=
    (polarAngularEnergy_eq_ofReal_integral K hnu.ne' z₀ B s r).symm
  refine (ENNReal.ofReal_le_ofReal hw).trans_eq ?_
  rw [ENNReal.ofReal_mul (mul_nonneg r.property.1.le hd.le),
    ENNReal.ofReal_mul r.property.1.le, hM]

end KnotHolonomy.ProofExecution20261113.OriginalFiniteConeEnergySelectsSmallMeridianAverages
