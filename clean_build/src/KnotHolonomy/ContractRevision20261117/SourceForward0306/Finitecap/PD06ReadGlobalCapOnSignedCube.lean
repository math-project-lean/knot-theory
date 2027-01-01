import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06SameGeneratorSignedPointTransport
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06TwoCopyAtTrueInterior
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06RecognizeRestrictionAtOneInteriorPoint
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD04 PD05 DG01.RationalCap
variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
private theorem readPositiveChange {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) (rank : Module.finrank ℝ E = n+1) (e f : OpenPartialHomeomorph Y E) (p : Y)
    (he : p ∈ e.source) (hf : p ∈ f.source)
    (der : DifferentiableAt ℝ (actualRelativeChartOverlap e f) (e p))
    (det : 0 < (fderiv ℝ (actualRelativeChartOverlap e f) (e p)).det)
    {u v : integralLocalHomology (n+1) p} (uv : u=v) {μ : integralLocalHomology (n+1) (0:E)}
    (unit : physicalChartToZero (n+1) e p he v = μ) :
    physicalChartToZero (n+1) f p hf u = μ := by
  have eq := physicalChartToZero_positive_overlap e f p he hf der det n rank
  exact (congrArg (physicalChartToZero (n+1) f p hf) uv).trans ((LinearMap.congr_fun eq v).symm.trans unit)
private theorem fourRank : Module.finrank ℝ (V 4) = 3+1 := by simp [V]
theorem pointRead_eq_of_positive4 (e f : OpenPartialHomeomorph Y (V 4)) (p : Y)
    (he : p ∈ e.source) (hf : p ∈ f.source) (der : DifferentiableAt ℝ (actualRelativeChartOverlap e f) (e p))
    (det : 0 < (fderiv ℝ (actualRelativeChartOverlap e f) (e p)).det) :
    physicalChartToZero 4 e p he = physicalChartToZero 4 f p hf :=
  physicalChartToZero_positive_overlap e f p he hf der det 3 fourRank
private theorem equal_read_fn {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module ℤ A] [Module ℤ B]
    (e f : A →ₗ[ℤ] B) (eq : e=f) {u v : A} (uv : u=v) {y : B} (h : e v=y) : f u=y :=
  (congrArg f uv).trans ((LinearMap.congr_fun eq v).symm.trans h)
theorem globalCapRead_on_signedCut (a : Y → OpenPartialHomeomorph Y (V 4)) (ac : ∀ p,p ∈ (a p).source)
    {C F : Set Y} (cf : C ⊆ F) (q : C) (inj : Injective (supportRestriction 4 (singleton_subset_iff.mpr q.property)))
    (z : supportH 4 F) (pos : positiveReadback 4 (trueFourPointOrientation a ac) z)
    (g : Bool → C(V 4,Y)) (glue : ∀ y,y 3 = -1 → g true y = g false y) (avoid : shellSet g ⊆ Cᶜ)
    (neg : ∀ y,g false y ≠ q.val) (wallq : MapsTo (g true) wall {q.val}ᶜ) (β : ℤ)
    (e : OpenPartialHomeomorph Y (V 4)) (he : q.val ∈ e.source)
    (eqread : physicalChartToZero 4 e q.val he = physicalChartToZero 4 (a q.val) q.val (ac q.val))
    (physical : physicalChartToZero 4 e q.val he (integralRelativeHomologyMap 4 (g true) wallq (β • wallCubeClass)) = literalFourClass) :
    supportRestriction 4 cf z = (integerToRationalRelativeH Cᶜ 4).hom (β • twoCopyCutClass g glue C avoid) := by
  exact originalPositiveRestriction_from_onePoint a ac cf q inj z pos _
    (equal_read_fn _ _ eqread (signedTwoCopyAtInterior g glue C avoid q neg wallq β) physical)
#print axioms globalCapRead_on_signedCut
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
