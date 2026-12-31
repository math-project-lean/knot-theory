import KnotHolonomy.Dots.Development.FlatCorrespondence.FamilyFundamentalBundle
import KnotHolonomy.Dots.Development.FlatCorrespondence.BirthRepresentationSmooth
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementPathChoices
import KnotHolonomy.Dots.Development.FlatCorrespondence.ManifoldCover

/-! Actual full SU2 and faithful smooth bundles of the proved signed birth
representation on the true complement times its actual open parameter interval.
The geometric group equivalence remains an explicit unsupplied input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- The already proved common signed birth interval as its actual open submanifold. -/
def birthParameterOpen (m : ℕ) (hm : 2 ≤ m) : TopologicalSpace.Opens ℝ :=
  ⟨birthParameterInterval m hm, isOpen_Ioo⟩

def birthParameterZero (m : ℕ) (hm : 2 ≤ m) : birthParameterOpen m hm :=
  ⟨0, zero_mem_birthParameterInterval m hm⟩

/-- Restriction of the already constructed genuine group family to its exact
open smooth domain, with no claim about the totalization off that interval. -/
def birthIntervalRepresentation (m : ℕ) (hm : 2 ≤ m) (t : birthParameterOpen m hm) :
    Family.CPresentation.Presented m →* SU2 := birthRepresentationCurve m hm t.val

/-- Every genuine group word is smooth on the actual open signed parameter manifold. -/
theorem birthIntervalRepresentation_word_contMDiff (m : ℕ) (hm : 2 ≤ m)
    (γ : Family.CPresentation.Presented m) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix2) ∞
      (fun t : birthParameterOpen m hm => (birthIntervalRepresentation m hm t γ : Matrix2)) := by
  intro t
  exact (contMDiffAt_subtype_iff (U := birthParameterOpen m hm)
    (f := fun u : ℝ => (birthRepresentationCurve m hm u γ : Matrix2))).mpr
    (birthRepresentationCurve_contDiffAt m hm t.property γ).contMDiffAt

variable (K : Representative) (b : Complement K) (m : ℕ) (hm : 2 ≤ m)
  (e : FundamentalGroup (Complement K) b ≃* Family.CPresentation.Presented m)

/-- The supplied based group identification transfers the genuine full family
onto the actual complement group; its geometric correctness is still an input. -/
def birthComplementRepresentation (t : birthParameterOpen m hm) :
    FundamentalGroup (Complement K) b →* SU2 :=
  (birthIntervalRepresentation m hm t).comp e.toMonoidHom

theorem birthComplementRepresentation_word_contMDiff (γ : FundamentalGroup (Complement K) b) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix2) ∞
      (fun t : birthParameterOpen m hm => (birthComplementRepresentation K b m hm e t γ : Matrix2)) :=
  birthIntervalRepresentation_word_contMDiff m hm (e γ)

/-- The genuine endpoint is the same literal model abelian representation. -/
theorem birthComplementRepresentation_zero :
    birthComplementRepresentation K b m hm e (birthParameterZero m hm) =
      (birthAbelianRepresentation m (Real.arcsin (1 / (2 * (m : ℝ))))).comp e.toMonoidHom := by
  change (birthRepresentationCurve m hm 0).comp e.toMonoidHom = _
  rw [birthRepresentationCurve_zero]

local instance birthBundleComplement_locallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

/-- The actual native full SU2 bundle of the whole signed representation family,
using reference paths selected from already proved global complement connectivity. -/
def birthComplementPrincipalBundleCore :
    FiberBundleCore (Complement K) (Complement K × birthParameterOpen m hm) SU2 :=
  familySU2PrincipalBundleCore (complementSimplyConnectedOpenCover K)
    (actualComplementReferencePaths K b) (birthComplementRepresentation K b m hm e)
    (fun γ => (birthComplementRepresentation_word_contMDiff K b m hm e γ).continuous)

/-- The same family has the existing faithful defining fiber, with its original norm. -/
def birthComplementFundamentalBundleCore :
    VectorBundleCore ℝ (Complement K × birthParameterOpen m hm) FundamentalFiber (Complement K) :=
  familyFundamentalBundleCore (complementSimplyConnectedOpenCover K)
    (actualComplementReferencePaths K b) (birthComplementRepresentation K b m hm e)
    (fun γ => (birthComplementRepresentation_word_contMDiff K b m hm e γ).continuous)

/-- Genuine joint native smoothness on the actual complement and open signed
interval is derived from word smoothness and actual spatial constant-word germs. -/
theorem birthComplementFundamentalBundleCore_smooth :
    (birthComplementFundamentalBundleCore K b m hm e).IsContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ :=
  familyFundamentalBundleCore_smooth (complementSimplyConnectedOpenCover K)
    (actualComplementReferencePaths K b) (birthComplementRepresentation K b m hm e)
    (fun γ => (birthComplementRepresentation_word_contMDiff K b m hm e γ).continuous)
    (𝓡 3) 𝓘(ℝ, ℝ) (birthComplementRepresentation_word_contMDiff K b m hm e)

end KnotHolonomy.Dots.Development.FlatCorrespondence
