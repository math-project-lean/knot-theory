import P040MP07NamedRationalClasses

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

/-- Exact point normalization of the retained ordered sphere-product cycle.
The final original receiver supplies this from the proved native sphere class. -/
def ActualSphereProductPositive : Prop :=
  ∀ z : Sphere2 × Sphere2,
    (PD06.absoluteRestriction (Sphere2 × Sphere2) 4 {z}).hom
      (absoluteShuffleClass22 (TopCat.of Sphere2) (TopCat.of Sphere2)
        originalSphereChain originalSphereChain originalSphereChain_closed originalSphereChain_closed) =
      chartPointClass 4 (actualSourceChart z) z (actualSourceChart_mem z) PD04.literalFourClass

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance signedPairT2 : T2Space (doubleTop x d n hn) := actualAuxiliaryDouble_hausdorff x d n hn

/-- Signed cardinality of the genuine ordered native pair. Finiteness,
source orientation, target orientation, and the derivative are all derived. -/
def actualSignedCount (f g : C(Sphere2,ActualCapInterior x d n hn)) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (𝓡 2) IC ∞ (fun z => (f z).val) →
    ContMDiff (𝓡 2) IC ∞ (fun z => (g z).val) →
    ActualPairRegular x d n hn f g → ℤ := by
  letI := capFilledChartedSpace x d n hn
  intro hf hg hreg
  letI := (actualCoincidences_finite x d n hn f g hf hg hreg).fintype
  exact ∑ z : actualCoincidences x d n hn f g,
    (SignType.sign (LinearMap.det (actualPairTransverseChart x d n hn f g hf hg hreg z).derivative.toLinearMap) : ℤ)

/-- Push of the actual ordered shuffle of the retained two sphere cycles. -/
def actualPairProductClass (f g : C(Sphere2,ActualCapInterior x d n hn)) :
    PD06.AbsoluteH (doubleTop x d n hn × doubleTop x d n hn) 4 :=
  (HomologicalComplex.homologyMap
    (qPush (TopCat.ofHom (orderedPairMap (firstCopyLeft x d n hn f) (firstCopyRight x d n hn g)))) 4).hom
    (absoluteShuffleClass22 (TopCat.of Sphere2) (TopCat.of Sphere2)
      originalSphereChain originalSphereChain originalSphereChain_closed originalSphereChain_closed)

include raw in
/-- The original normalized relative Thom evaluation equals the actual
signed count already over Q, before the auxiliary-double complex comparison. -/
theorem actualSignedCount_thom_of_product_positive (positive : ActualSphereProductPositive) (f g : C(Sphere2,ActualCapInterior x d n hn)) :
    letI := capFilledChartedSpace x d n hn
    ∀ (hf : ContMDiff (𝓡 2) IC ∞ (fun z => (f z).val))
      (hg : ContMDiff (𝓡 2) IC ∞ (fun z => (g z).val))
      (hreg : ActualPairRegular x d n hn f g),
    originalAmbientThomEvaluation x d n hn raw
      ((PD06.absoluteRestriction (doubleTop x d n hn × doubleTop x d n hn) 4
        (actualDiagonal (X:=doubleTop x d n hn))).hom (actualPairProductClass x d n hn f g)) =
      (actualSignedCount x d n hn f g hf hg hreg : ℚ) := by
  letI := capFilledChartedSpace x d n hn
  intro hf hg hreg
  letI : Fintype (pairCoincidences (doubleTop x d n hn) (firstCopyLeft x d n hn f)
      (firstCopyRight x d n hn g)) := (actualCoincidences_finite x d n hn f g hf hg hreg).fintype
  exact originalDouble_absolute_signed_sum x d n hn raw
    (firstCopyLeft x d n hn f) (firstCopyRight x d n hn g)
    (actualPairTransverseChart x d n hn f g hf hg hreg)
    (absoluteShuffleClass22 (TopCat.of Sphere2) (TopCat.of Sphere2)
      originalSphereChain originalSphereChain originalSphereChain_closed originalSphereChain_closed)
    (fun z => positive z.val)

include raw in
theorem actualSignedCount_complex_of_product_positive (positive : ActualSphereProductPositive) (f g : C(Sphere2,ActualCapInterior x d n hn)) :
    letI := capFilledChartedSpace x d n hn
    ∀ (hf : ContMDiff (𝓡 2) IC ∞ (fun z => (f z).val))
      (hg : ContMDiff (𝓡 2) IC ∞ (fun z => (g z).val))
      (hreg : ActualPairRegular x d n hn f g),
    (actualSignedCount x d n hn f g hf hg hreg : ℂ) =
      DG07.originalIntersectionPairing x d n hn
        ((HomologicalComplex.homologyMap (qPush (TopCat.ofHom (firstCopySphereMap x d n hn f))) 2).hom
          currentPositiveSphereGenerator)
        ((HomologicalComplex.homologyMap (qPush (TopCat.ofHom (firstCopySphereMap x d n hn g))) 2).hom
          currentPositiveSphereGenerator) := by
  letI := capFilledChartedSpace x d n hn
  intro hf hg hreg
  letI : Fintype (pairCoincidences (doubleTop x d n hn)
      (surfacePairLeft (X:=TopCat.of Sphere2) (W:=TopCat.of Sphere2) (firstCopySphereMap x d n hn f))
      (surfacePairRight (X:=TopCat.of Sphere2) (W:=TopCat.of Sphere2) (firstCopySphereMap x d n hn g))) :=
    (actualCoincidences_finite x d n hn f g hf hg hreg).fintype
  have h := originalDouble_surface_signed_pairing x d n hn raw
    (TopCat.of Sphere2) (TopCat.of Sphere2)
    (firstCopySphereMap x d n hn f) (firstCopySphereMap x d n hn g)
    (actualPairTransverseChart x d n hn f g hf hg hreg)
    originalSphereChain originalSphereChain originalSphereChain_closed originalSphereChain_closed
    (fun z => positive z.val)
  simp only [originalSphereChain_class] at h
  refine Eq.trans ?_ h
  apply congrArg (fun m : ℤ => (m:ℂ))
  unfold actualSignedCount
  apply Finset.sum_congr
  · ext z
    simp only [Finset.mem_univ]
  · intro z hz
    rfl

include raw in
/-- The MP07 pairing remains rational and uses the original PD11 relative
cap inverse and the same PD12 physical cup pairing. -/
theorem actualSignedCount_rational_of_product_positive (positive : ActualSphereProductPositive) (f g : C(Sphere2,ActualCapInterior x d n hn)) :
    letI := capFilledChartedSpace x d n hn
    ∀ (hf : ContMDiff (𝓡 2) IC ∞ (fun z => (f z).val))
      (hg : ContMDiff (𝓡 2) IC ∞ (fun z => (g z).val))
      (hreg : ActualPairRegular x d n hn f g),
    (actualSignedCount x d n hn f g hf hg hreg : ℚ) =
      PD12.originalPhysicalCupPairing x d n hn
        ((PD11.originalPhysicalDuality x d n hn).symm (actualRationalMembrane x d n hn f))
        ((PD11.originalPhysicalDuality x d n hn).symm (actualRationalMembrane x d n hn g)) := by
  letI := capFilledChartedSpace x d n hn
  intro hf hg hreg
  apply (Rat.cast_injective (α:=ℂ))
  rw [Rat.cast_intCast]
  exact (actualSignedCount_complex_of_product_positive x d n hn raw positive f g hf hg hreg).trans
    (actualRationalMembrane_pairing x d n hn f g)

/-- The receiving pairing is on the original named rational E homology
classes, with their actual PD11 relative cap-preimages. -/
theorem actualSignedCount_named_of_product_positive (positive : ActualSphereProductPositive) (p : ℕ)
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
          (CurrentCoefficients.currentFilledRationalMembrane x d (p+1) (Nat.zero_lt_succ p) k l)) := by
  letI := capFilledChartedSpace x d (p+1) (Nat.zero_lt_succ p)
  intro hf hg hreg
  have he := actualSignedCount_rational_of_product_positive x d (p+1) (Nat.zero_lt_succ p) rawp positive f g hf hg hreg
  rw [actualRationalMembrane_eq_named x d p f j i hclassf,
    actualRationalMembrane_eq_named x d p g k l hclassg] at he
  exact he

#print axioms actualSignedCount_thom_of_product_positive
#print axioms actualSignedCount_complex_of_product_positive
#print axioms actualSignedCount_rational_of_product_positive
#print axioms actualSignedCount_named_of_product_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040MP07
