-- Original retained source proof, rechecked on fixed V001; import paths and warning policy only adapted.
import P040ReusePD06OriginalProductAxisParity
import P040ReusePD05ActualDG06EightConsumer
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter CategoryTheory DifferentialGeometry.Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open GC01 GC02 GC11 PD04 PD06 DG01 DG01.RationalCap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
theorem physicalEightPointReadback_bothAxes (e : OpenPartialHomeomorph (X × Y) (DoubleCoordinates × DoubleCoordinates))
    (p : X × Y) (hp : p ∈ e.source) :
    let a := convertChartModel timeFirstDoubleEight e
    let b := convertChartModel nativeDoubleEight e
    let ha : p ∈ a.source := ⟨hp,trivial⟩
    let hb : p ∈ b.source := ⟨hp,trivial⟩
    physicalChartToZero 8 a p ha = physicalChartToZero 8 b p hb := by
  dsimp only
  let a := convertChartModel timeFirstDoubleEight e
  let b := convertChartModel nativeDoubleEight e
  have ha : p ∈ a.source := ⟨hp,trivial⟩
  have hb : p ∈ b.source := ⟨hp,trivial⟩
  have eq : (actualRelativeChartOverlap a b : V 8 → V 8) =ᶠ[𝓝 (a p)] (productTimeParity : V 8 → V 8) := by
    filter_upwards [a.open_target.mem_nhds (a.map_source ha)] with u hu
    change b (a.symm u) = productTimeParity u
    have rel (t : X × Y) : b t = productTimeParity (a t) := (productTimeParity_preserves_original_axes (e t)).symm
    rw [rel,a.right_inv hu]
  have der : HasFDerivAt (actualRelativeChartOverlap a b) productTimeParity.toContinuousLinearMap (a p) :=
    productTimeParity.toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq eq
  apply physicalChartToZero_positive_overlap a b p ha hb der.differentiableAt _ 7 (by simp [V])
  change 0 < (fderiv ℝ (actualRelativeChartOverlap a b) (a p)).det
  rw [der.fderiv,productTimeParity_det];norm_num
theorem samePrimitivePointOrientation {Z F : Type} [TopologicalSpace Z] [T2Space Z] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (n : ℕ) (μ : integralLocalHomology n (0:F))
    (a b : Z → OpenPartialHomeomorph Z F) (ac : ∀ p,p ∈ (a p).source) (bc : ∀ p,p ∈ (b p).source)
    (h : ∀ p,physicalChartToZero n (a p) p (ac p) = physicalChartToZero n (b p) p (bc p)) :
    primitivePointOrientation n μ a ac = primitivePointOrientation n μ b bc := by
  funext p
  let A := actualPhysicalChartNormalizingIso n (a p) p (ac p)
  let B := actualPhysicalChartNormalizingIso n (b p) p (bc p)
  have H : A.hom.hom = B.hom.hom := ((actualPhysicalChartNormalizingIso_hom n (a p) p (ac p)).trans (h p)).trans
    (actualPhysicalChartNormalizingIso_hom n (b p) p (bc p)).symm
  have eq : A = B := by apply CategoryTheory.Iso.ext;ext z;exact LinearMap.congr_fun H z
  change (integerToRationalRelativeH ({p}ᶜ) n).hom (A.inv.hom μ) = (integerToRationalRelativeH ({p}ᶜ) n).hom (B.inv.hom μ)
  rw [eq]
theorem originalEightPointClass_bothAxes (a : X → OpenPartialHomeomorph X DoubleCoordinates)
    (b : Y → OpenPartialHomeomorph Y DoubleCoordinates) (ac : ∀ p,p ∈ (a p).source) (bc : ∀ p,p ∈ (b p).source) :
    let e := fun p : X × Y => (a p.1).prod (b p.2)
    let f := fun p => convertChartModel timeFirstDoubleEight (e p)
    let g := fun p => convertChartModel nativeDoubleEight (e p)
    let fc : ∀ p,p ∈ (f p).source := fun p => ⟨⟨ac p.1,bc p.2⟩,trivial⟩
    let gc : ∀ p,p ∈ (g p).source := fun p => ⟨⟨ac p.1,bc p.2⟩,trivial⟩
    trueEightPointOrientation f fc = trueEightPointOrientation g gc := by
  dsimp only
  apply samePrimitivePointOrientation 8 literalEightClass
  intro p
  exact physicalEightPointReadback_bothAxes ((a p.1).prod (b p.2)) p ⟨ac p.1,bc p.2⟩
#print axioms physicalEightPointReadback_bothAxes
#print axioms originalEightPointClass_bothAxes
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
