import KnotHolonomy.Dots.Development.FlatCorrespondence.FamilyRepresentationBundle
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeFundamentalConnection

/-! The existing faithful defining fiber supplies the genuine smooth native
vector bundle of a parameterized full SU2 representation. Joint transition
smoothness follows from actual constant spatial words and smooth word evaluation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {T : Type*} [TopologicalSpace T] {ι : Type*} {b : X}
  (C : SimplyConnectedOpenCover X ι) (p : (x : X) → Path.Homotopic.Quotient b x)
  (ρ : T → (FundamentalGroup X b →* SU2))
  (hρ : ∀ γ, Continuous (fun t => (ρ t γ : Matrix2)))

include hρ in
/-- Matrix continuity gives continuity in the actual full SU2 subtype topology. -/
theorem familyWord_continuous_su2 (γ : FundamentalGroup X b) : Continuous (fun t => ρ t γ) :=
  (hρ γ).subtype_mk (fun t => (ρ t γ).property)

/-- The actual full principal family bundle, with its original SU2 fiber. -/
def familySU2PrincipalBundleCore : FiberBundleCore ι (X × T) SU2 :=
  familyRepresentationBundleCore C p ρ (familyWord_continuous_su2 ρ hρ)

include hρ in
/-- Matrix transition continuity is proved directly from the actual spatial word germ. -/
theorem familyMatrixTransition_continuousAt (i j : ι) {z : X × T}
    (hz : z.1 ∈ C.baseSet i ∩ C.baseSet j) :
    ContinuousAt (fun w => (familyRepresentationTransition (G := SU2) C p ρ i j w : Matrix2)) z := by
  exact ((hρ _).continuousAt.comp continuous_snd.continuousAt).congr_of_eventuallyEq
    ((familyRepresentationTransition_word_germ C p ρ i j hz).mono
      (fun _ h => congrArg (fun U : SU2 => (U : Matrix2)) h))

/-- The existing faithful real defining fiber, without changing its norm. -/
def familyFundamentalBundleCore : VectorBundleCore ℝ (X × T) FundamentalFiber ι where
  baseSet i := C.baseSet i ×ˢ univ
  isOpen_baseSet i := (C.isOpen_baseSet i).prod isOpen_univ
  indexAt z := C.indexAt z.1
  mem_baseSet_at z := ⟨C.mem_baseSet_at z.1, mem_univ _⟩
  coordChange i j z := fundamentalAction (familyRepresentationTransition (G := SU2) C p ρ i j z)
  coordChange_self i z _ v := by rw [familyRepresentationTransition_self, fundamentalAction_one]
  continuousOn_coordChange i j := by
    intro z hz
    exact (matrixFundamentalAction.continuous.continuousAt.comp
      (familyMatrixTransition_continuousAt C p ρ hρ i j ⟨hz.1.1, hz.2.1⟩)).continuousWithinAt
  coordChange_comp i j k z _ v := by
    rw [← fundamentalAction_mul, familyRepresentationTransition_comp]

/-- Fixed-time transition operators are exactly those of the already existing
representation-derived defining bundle. -/
theorem familyFundamentalBundleCore_slice_coordChange (t : T) (i j : ι) (x : X) :
    (familyFundamentalBundleCore C p ρ hρ).coordChange i j (x, t) =
      (fundamentalBundleCore C p (ρ t)).coordChange i j x := rfl

section Smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] [ChartedSpace H X] (I : ModelWithCorners ℝ E H)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] [ChartedSpace H' T] (J : ModelWithCorners ℝ F H')
  (hsmooth : ∀ γ, ContMDiff J 𝓘(ℝ, Matrix2) ∞ (fun t => (ρ t γ : Matrix2)))
include hsmooth

/-- Genuine smooth matrix word evaluation yields joint smoothness on the
actual product overlap, because the spatial word is constant as a germ. -/
theorem familyMatrixTransition_contMDiffAt (i j : ι) {z : X × T}
    (hz : z.1 ∈ C.baseSet i ∩ C.baseSet j) :
    ContMDiffAt (I.prod J) 𝓘(ℝ, Matrix2) ∞
      (fun w => (familyRepresentationTransition (G := SU2) C p ρ i j w : Matrix2)) z := by
  exact ((hsmooth _ z.2).comp z contMDiffAt_snd).congr_of_eventuallyEq
    ((familyRepresentationTransition_word_germ C p ρ i j hz).mono
      (fun _ h => congrArg (fun U : SU2 => (U : Matrix2)) h))

/-- The genuine native smooth-vector-bundle mixin, proved on its actual
transition operators. No temporal connection or global trivialization is an input. -/
theorem familyFundamentalBundleCore_smooth :
    (familyFundamentalBundleCore C p ρ hρ).IsContMDiff (I.prod J) ∞ where
  contMDiffOn_coordChange i j z hz :=
    (matrixFundamentalAction.contDiff.contDiffAt.contMDiffAt.comp z
      (familyMatrixTransition_contMDiffAt C p ρ I J hsmooth i j ⟨hz.1.1, hz.2.1⟩)).contMDiffWithinAt

end Smooth
end KnotHolonomy.Dots.Development.FlatCorrespondence
