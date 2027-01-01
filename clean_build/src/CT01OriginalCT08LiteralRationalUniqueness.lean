import CT01LiteralRationalHomologyDenominators
import CT01OriginalCT08LiteralRationalCallsite
import CT01OriginalCT08IntegralUniqueness
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 270000
set_option maxRecDepth 1024
open Set Function CategoryTheory DifferentialGeometry.Topology Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalCT08LiteralRationalUniqueness
open CT01LiteralIntegralRationalAbsolute CT01LiteralRationalOriginalPointMark CT01LiteralRationalLocalization
open CT01OriginalCT08IntegralUniqueness CT01OriginalOutgoingPositiveIntegralFill
open CT01ActualSmoothChartSign CT01ActualOriginalSurfaceRay CT01ActualOutgoingIntegerCoordinate
open CT01ActualOutgoingPointExcision
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open SourceActualCapIntrinsicCollar
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open GP031044Record GP031045V2 GP031050
attribute [local instance] quotientTopology
local notation "E" => EuclideanSpace ℝ (Fin 2)

section Generic
variable {X : Type} [TopologicalSpace X]

/-- Transfer injectivity on the same point complement to ℚ, by clearing
denominators in the absolute class and killing the torsion in the very same
relative coefficient kernel. -/
theorem rationalAbsoluteRestriction_injective_of_integral (n : ℕ) (K : Set X)
    (inj : Injective (integralAbsoluteToRelative n Kᶜ)) :
    Injective (absoluteRestriction n K).hom := by
  let P := absoluteRestriction n K
  let f := integerToRationalAbsoluteH X n
  let g := integerToRationalRelativeH Kᶜ n
  have zero (y : AbsoluteH X n) (hy : P.hom y = 0) : y = 0 := by
    obtain ⟨m,hm,z,hz⟩ := absolute_homology_clears_denominators (X:=X) n y
    have hq : g.hom (integralAbsoluteToRelative n Kᶜ z) = 0 := by
      calc
        _ = P.hom (f.hom z) := (integerToRationalAbsoluteH_restrict n K z).symm
        _ = P.hom (m • y) := congrArg P.hom hz.symm
        _ = 0 := by rw [map_nsmul,hy,nsmul_zero]
    obtain ⟨l,hl,ht⟩ := (actual_relative_integer_to_rational Kᶜ n).2 _ hq
    have hz0 : l • z = 0 := inj (by rw [map_nsmul,ht,map_zero])
    have hny : (l*m) • y = 0 := by
      calc
        (l*m) • y = l • (m • y) := mul_smul l m y
        _ = l • f.hom z := congrArg (fun a : AbsoluteH X n => l • a) hz
        _ = f.hom (l • z) := (map_nsmul f.hom l z).symm
        _ = 0 := (congrArg f.hom hz0).trans (map_zero f.hom)
    rw [←Nat.cast_smul_eq_nsmul ℚ] at hny
    exact (smul_eq_zero.mp hny).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos hl hm)))
  intro u v huv
  exact sub_eq_zero.mp (zero (u-v) (by rw [map_sub,huv,sub_self]))

end Generic

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G

theorem original_CT08_rational_absolute_restriction_at_legal_q_injective
    (t : T) (ht : t.val < capCollarWidth x d) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) :
    Injective (absoluteRestriction 2 ({sameOutgoingPoint x d G t η hη hlt}:Set Y)).hom :=
  rationalAbsoluteRestriction_injective_of_integral 2 _
    (original_CT08_absolute_restriction_at_legal_q_injective x d G t ht η hη hlt)

/-- Existence and uniqueness among ALL classes in the literal archived PD06
rational absolute target, for the original global physical ray. Every genuine
positive correction reads the exact old corrected-chart cube mark. -/
theorem original_CT08_unique_actual_positive_rational_absolute_class (P : GP01Data x d G) :
    letI := originalSigmaChartedSpace x d G
    letI := GP031052.originalSigmaIsManifold x d G P
    letI := GP031054.originalSigmaHausdorff x d G
    ∃ O : SmoothOrientation (n:=2) Y,
      (∀ p w, 0 < O.topForm p w ↔ actualSigmaRay x d G P p w) ∧
      ∃! u : AbsoluteH Y 2, ∀ (p : Y) (R : E ≃L[ℝ] E),
        0 < R.toContinuousLinearMap.det * physicalSurfaceChartCoefficient O p p →
        (absoluteRestriction 2 {p}).hom u = rationalOriginalPhysicalPointMark p R := by
  let := originalSigmaChartedSpace x d G
  let := GP031052.originalSigmaIsManifold x d G P
  let := GP031054.originalSigmaHausdorff x d G
  obtain ⟨O,ray,c,hc,_⟩ := original_CT08_unique_actual_positive_integral_absolute_class x d G P
  let u : AbsoluteH Y 2 := (integerToRationalAbsoluteH Y 2).hom c
  have marks := rationalActualPositiveAbsolute_restriction O c hc
  refine ⟨O,ray,u,marks,?_⟩
  intro v hv
  obtain ⟨t,ht,_⟩ := existsOriginalOutgoingTrimPositiveIntegralFill x d G
  let η := t.val/2
  have hp : 0 < t.val := t.property.1
  have hη : 0 < η := by dsimp [η]; linarith
  have hlt : η<t.val := by dsimp [η]; linarith
  let q := sameOutgoingPoint x d G t η hη hlt
  let R := surfacePointCorrection O q
  have hR := surfacePointCorrection_pos O q
  exact original_CT08_rational_absolute_restriction_at_legal_q_injective x d G t ht η hη hlt
    ((hv q R hR).trans (marks q R hR).symm)

#print axioms rationalAbsoluteRestriction_injective_of_integral
#print axioms original_CT08_rational_absolute_restriction_at_legal_q_injective
#print axioms original_CT08_unique_actual_positive_rational_absolute_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalCT08LiteralRationalUniqueness
