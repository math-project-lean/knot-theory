import P040MP07SignedPairingCore
import P040SpherePositivePoint

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option maxRecDepth 6000
open Set Function CategoryTheory
open scoped TensorProduct ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040MP07
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open DG08 DG08.NativeCut CurrentSphereGeometry GC01 DG01 DG01.RationalCap DG07 P040DG11 P040Sphere
open DG10R986 DG10R987 DG10R991 DG10C993 DG10R992

theorem originalSphereChain_positive (p : Sphere2) :
    (PD06.absoluteRestriction Sphere2 2 {p}).hom
      (absoluteCycleClass (TopCat.of Sphere2) 1 originalSphereChain originalSphereChain_closed) =
      chartPointClass 2 (spherePositiveChart p) p (spherePositiveChart_source p) PD04.literalPlaneTwo := by
  rw [originalSphereChain_class,absoluteRestriction_is_projection (TopCat.of Sphere2)]
  exact sphere_positive_point p

/-- The actual north-minus-south sphere cycle on each ordered factor
has the fixed positive local four-class in the centered transverse chart. -/
theorem originalSphereProduct_positive (z : Sphere2 × Sphere2) :
    (PD06.absoluteRestriction (Sphere2 × Sphere2) 4 {z}).hom
      (absoluteShuffleClass22 (TopCat.of Sphere2) (TopCat.of Sphere2)
        originalSphereChain originalSphereChain originalSphereChain_closed originalSphereChain_closed) =
      chartPointClass 4 (actualSourceChart z) z (actualSourceChart_mem z) PD04.literalFourClass :=
  absoluteShuffleClass22_positive_centered (TopCat.of Sphere2) (TopCat.of Sphere2)
    originalSphereChain originalSphereChain originalSphereChain_closed originalSphereChain_closed
    (spherePositiveChart z.1) z.1 (spherePositiveChart_source z.1)
    (spherePositiveChart z.2) z.2 (spherePositiveChart_source z.2)
    (originalSphereChain_positive z.1) (originalSphereChain_positive z.2)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance finalSignedPairT2 : T2Space (doubleTop x d n hn) := actualAuxiliaryDouble_hausdorff x d n hn

include raw in
theorem actualSignedCount_thom (f g : C(Sphere2,ActualCapInterior x d n hn)) :
    letI := capFilledChartedSpace x d n hn
    ∀ (hf : ContMDiff (𝓡 2) IC ∞ (fun z => (f z).val))
      (hg : ContMDiff (𝓡 2) IC ∞ (fun z => (g z).val))
      (hreg : ActualPairRegular x d n hn f g),
    originalAmbientThomEvaluation x d n hn raw
      ((PD06.absoluteRestriction (doubleTop x d n hn × doubleTop x d n hn) 4
        (actualDiagonal (X:=doubleTop x d n hn))).hom (actualPairProductClass x d n hn f g)) =
      (actualSignedCount x d n hn f g hf hg hreg : ℚ) :=
  actualSignedCount_thom_of_product_positive x d n hn raw originalSphereProduct_positive f g

include raw in
theorem actualSignedCount_complex (f g : C(Sphere2,ActualCapInterior x d n hn)) :
    letI := capFilledChartedSpace x d n hn
    ∀ (hf : ContMDiff (𝓡 2) IC ∞ (fun z => (f z).val))
      (hg : ContMDiff (𝓡 2) IC ∞ (fun z => (g z).val))
      (hreg : ActualPairRegular x d n hn f g),
    (actualSignedCount x d n hn f g hf hg hreg : ℂ) =
      DG07.originalIntersectionPairing x d n hn
        ((HomologicalComplex.homologyMap (qPush (TopCat.ofHom (firstCopySphereMap x d n hn f))) 2).hom
          currentPositiveSphereGenerator)
        ((HomologicalComplex.homologyMap (qPush (TopCat.ofHom (firstCopySphereMap x d n hn g))) 2).hom
          currentPositiveSphereGenerator) :=
  actualSignedCount_complex_of_product_positive x d n hn raw originalSphereProduct_positive f g

include raw in
theorem actualSignedCount_rational (f g : C(Sphere2,ActualCapInterior x d n hn)) :
    letI := capFilledChartedSpace x d n hn
    ∀ (hf : ContMDiff (𝓡 2) IC ∞ (fun z => (f z).val))
      (hg : ContMDiff (𝓡 2) IC ∞ (fun z => (g z).val))
      (hreg : ActualPairRegular x d n hn f g),
    (actualSignedCount x d n hn f g hf hg hreg : ℚ) =
      PD12.originalPhysicalCupPairing x d n hn
        ((PD11.originalPhysicalDuality x d n hn).symm (actualRationalMembrane x d n hn f))
        ((PD11.originalPhysicalDuality x d n hn).symm (actualRationalMembrane x d n hn g)) :=
  actualSignedCount_rational_of_product_positive x d n hn raw originalSphereProduct_positive f g

theorem actualSignedCount_named (p : ℕ)
    (f g : C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p)))
    (j k : Fin (p+1)) (i l : Fin 2)
    (hclassf : DG08961.smoothPhysicalClass x d p f = MP01Port.actualAdjacentMembrane x d p j i)
    (hclassg : DG08961.smoothPhysicalClass x d p g = MP01Port.actualAdjacentMembrane x d p k l)
    (rawp : ASDSetup.Raw.{uRaw36} d.disk (p+1) x.omega) :
    letI := capFilledChartedSpace x d (p+1) (Nat.zero_lt_succ p)
    ∀ (hf : ContMDiff (𝓡 2) IC ∞ (fun z => (f z).val))
      (hg : ContMDiff (𝓡 2) IC ∞ (fun z => (g z).val))
      (hreg : ActualPairRegular x d (p+1) (Nat.zero_lt_succ p) f g),
    (actualSignedCount x d (p+1) (Nat.zero_lt_succ p) f g hf hg hreg : ℚ) =
      PD12.originalPhysicalCupPairing x d (p+1) (Nat.zero_lt_succ p)
        ((PD11.originalPhysicalDuality x d (p+1) (Nat.zero_lt_succ p)).symm
          (CurrentCoefficients.currentFilledRationalMembrane x d (p+1) (Nat.zero_lt_succ p) j i))
        ((PD11.originalPhysicalDuality x d (p+1) (Nat.zero_lt_succ p)).symm
          (CurrentCoefficients.currentFilledRationalMembrane x d (p+1) (Nat.zero_lt_succ p) k l)) :=
  actualSignedCount_named_of_product_positive x d originalSphereProduct_positive p f g j k i l hclassf hclassg rawp

#print axioms originalSphereProduct_positive
#print axioms actualSignedCount_thom
#print axioms actualSignedCount_complex
#print axioms actualSignedCount_rational
#print axioms actualSignedCount_named
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040MP07
