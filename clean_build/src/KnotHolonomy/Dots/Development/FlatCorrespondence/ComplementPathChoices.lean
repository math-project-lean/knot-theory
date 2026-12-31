import KnotHolonomy.Dots.Development.FlatCorrespondence.PathRepresentation
import KnotHolonomy.Family.KnotComplementPathConnected

/-!
# Reference paths supplied by existing actual complement geometry

The shared Sard-based joining construction proves global path connectedness of
this genuine complement. It is stronger than local chart connectivity and is
independent of any presentation/peripheral theorem. The basepoint stays explicit;
no continuity of the selected reference paths is claimed.
-/
noncomputable section
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

/-- Exact shared global connectivity input, with no representation or peripheral premise. -/
theorem actualComplement_pathConnected (K : Representative) :
    PathConnectedSpace (Complement K) :=
  KnotHolonomy.Family.KnotComplementPathConnected.complement_pathConnected K

/-- Normalized actual path classes, selected from the proved global joining theorem. -/
def actualComplementReferencePaths (K : Representative) (b x : Complement K) :
    Path.Homotopic.Quotient b x := referencePaths b x

@[simp] theorem actualComplementReferencePaths_base (K : Representative) (b : Complement K) :
    actualComplementReferencePaths K b b = Path.Homotopic.Quotient.refl b :=
  referencePaths_base b

/-- Full group holonomy recovery uses these actual normalized choices. -/
theorem actualComplementReferencePaths_holonomy (K : Representative) (b : Complement K)
    {G : Type*} [Group G] (ρ : FundamentalGroup (Complement K) b →* G) :
    transportHolonomy ρ (actualComplementReferencePaths K b) = ρ :=
  transportHolonomy_eq ρ _ (actualComplementReferencePaths_base K b)

end KnotHolonomy.Dots.Development.FlatCorrespondence
