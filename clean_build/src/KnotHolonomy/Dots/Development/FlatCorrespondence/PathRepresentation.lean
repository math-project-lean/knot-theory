import KnotHolonomy.Dots.Development.BoundaryTransport.PathFunctor
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# A representation acts on actual path classes

These constructions use Mathlib's native endpoint-relative path homotopy classes
and its actual fundamental group. Reference paths are explicit set-theoretic data;
no continuous global path choice or principal-bundle triviality is asserted.
Chronological composition is later transport on the left, as in BoundaryTransport.
-/
noncomputable section
open CategoryTheory
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] {b : X}

/-- Close an actual path class using the supplied actual reference path classes. -/
def basedLoop (p : (x : X) → Path.Homotopic.Quotient b x) {x y : X}
    (γ : Path.Homotopic.Quotient x y) : FundamentalGroup X b :=
  ((p x).trans γ).trans (p y).symm

@[simp] theorem basedLoop_refl (p : (x : X) → Path.Homotopic.Quotient b x) (x : X) :
    basedLoop p (Path.Homotopic.Quotient.refl x) = 1 := by
  change ((p x).trans (Path.Homotopic.Quotient.refl x)).trans (p x).symm =
    Path.Homotopic.Quotient.refl b
  simp only [Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]

/-- Native fundamental-group multiplication reverses chronological concatenation. -/
theorem basedLoop_trans (p : (x : X) → Path.Homotopic.Quotient b x)
    {x y z : X} (γ : Path.Homotopic.Quotient x y) (η : Path.Homotopic.Quotient y z) :
    basedLoop p (γ.trans η) = basedLoop p η * basedLoop p γ := by
  simp only [basedLoop, FundamentalGroup.mul_def, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (p y).symm (p y),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

@[simp] theorem basedLoop_at_base (p : (x : X) → Path.Homotopic.Quotient b x)
    (hp : p b = Path.Homotopic.Quotient.refl b) (γ : FundamentalGroup X b) :
    basedLoop p γ = γ := by
  have hs : (Path.Homotopic.Quotient.refl b).symm = Path.Homotopic.Quotient.refl b := rfl
  simp only [basedLoop, hp, Path.Homotopic.Quotient.refl_trans, hs,
    Path.Homotopic.Quotient.trans_refl]

/-- The original representation evaluated on the actual closed path class. -/
def representationTransport (ρ : FundamentalGroup X b →* G)
    (p : (x : X) → Path.Homotopic.Quotient b x) {x y : X}
    (γ : Path.Homotopic.Quotient x y) : G := ρ (basedLoop p γ)

@[simp] theorem representationTransport_refl (ρ : FundamentalGroup X b →* G)
    (p : (x : X) → Path.Homotopic.Quotient b x) (x : X) :
    representationTransport ρ p (Path.Homotopic.Quotient.refl x) = 1 := by
  unfold representationTransport
  rw [basedLoop_refl, map_one]

theorem representationTransport_trans (ρ : FundamentalGroup X b →* G)
    (p : (x : X) → Path.Homotopic.Quotient b x) {x y z : X}
    (γ : Path.Homotopic.Quotient x y) (η : Path.Homotopic.Quotient y z) :
    representationTransport ρ p (γ.trans η) =
      representationTransport ρ p η * representationTransport ρ p γ := by
  simp only [representationTransport, basedLoop_trans, map_mul]

theorem representationTransport_symm (ρ : FundamentalGroup X b →* G)
    (p : (x : X) → Path.Homotopic.Quotient b x) {x y : X}
    (γ : Path.Homotopic.Quotient x y) :
    representationTransport ρ p γ.symm = (representationTransport ρ p γ)⁻¹ := by
  apply mul_eq_one_iff_eq_inv.mp
  rw [← representationTransport_trans, Path.Homotopic.Quotient.trans_symm,
    representationTransport_refl]

/-- Genuine native functor; the carrier retains the full group, including its center. -/
def transportFunctor (ρ : FundamentalGroup X b →* G)
    (p : (x : X) → Path.Homotopic.Quotient b x) : FundamentalGroupoid X ⥤ Type _ where
  obj _ := G
  map γ := TypeCat.ofHom (fun u => representationTransport ρ p γ * u)
  map_id x := by
    apply ConcreteCategory.hom_ext
    intro u
    change representationTransport ρ p (Path.Homotopic.Quotient.refl x.as) * u = u
    rw [representationTransport_refl, one_mul]
  map_comp γ η := by
    apply ConcreteCategory.hom_ext
    intro u
    change representationTransport ρ p (γ.trans η) * u =
      representationTransport ρ p η * (representationTransport ρ p γ * u)
    rw [representationTransport_trans, mul_assoc]

/-- The loop representation of the constructed transport. -/
def transportHolonomy (ρ : FundamentalGroup X b →* G)
    (p : (x : X) → Path.Homotopic.Quotient b x) : FundamentalGroup X b →* G where
  toFun := representationTransport ρ p
  map_one' := representationTransport_refl ρ p b
  map_mul' γ η := representationTransport_trans ρ p η γ

/-- Literal recovery of the input representation, with no adjoint quotient. -/
theorem transportHolonomy_eq (ρ : FundamentalGroup X b →* G)
    (p : (x : X) → Path.Homotopic.Quotient b x)
    (hp : p b = Path.Homotopic.Quotient.refl b) : transportHolonomy ρ p = ρ := by
  ext γ
  exact congrArg ρ (basedLoop_at_base p hp γ)

/-- Closing one of the chosen normalized reference paths gives the trivial loop. -/
theorem basedLoop_reference (p : (x : X) → Path.Homotopic.Quotient b x)
    (hp : p b = Path.Homotopic.Quotient.refl b) (x : X) : basedLoop p (p x) = 1 := by
  change ((p b).trans (p x)).trans (p x).symm = Path.Homotopic.Quotient.refl b
  rw [hp, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm]

/-- Normalized reference paths transport by the group identity, without forgetting its center. -/
theorem representationTransport_reference (ρ : FundamentalGroup X b →* G)
    (p : (x : X) → Path.Homotopic.Quotient b x)
    (hp : p b = Path.Homotopic.Quotient.refl b) (x : X) :
    representationTransport ρ p (p x) = 1 := by
  unfold representationTransport
  rw [basedLoop_reference p hp, map_one]

/-- Normalized path choices exist under the explicit actual path-connectedness input. -/
def referencePaths [PathConnectedSpace X] (b : X) (x : X) : Path.Homotopic.Quotient b x := by
  classical
  exact if h : x = b then (Path.Homotopic.Quotient.refl b).cast rfl h
  else ⟦PathConnectedSpace.somePath b x⟧

@[simp] theorem referencePaths_base [PathConnectedSpace X] (b : X) :
    referencePaths b b = Path.Homotopic.Quotient.refl b := by simp [referencePaths]

@[simp] theorem referencePaths_holonomy [PathConnectedSpace X] (b : X)
    (ρ : FundamentalGroup X b →* G) : transportHolonomy ρ (referencePaths b) = ρ :=
  transportHolonomy_eq ρ (referencePaths b) (referencePaths_base b)


/-- The actual loop changing one path frame to another at the same point. -/
def frameChangeLoop {x : X} (p q : Path.Homotopic.Quotient b x) :
    FundamentalGroup X b := p.trans q.symm

@[simp] theorem frameChangeLoop_self {x : X} (p : Path.Homotopic.Quotient b x) :
    frameChangeLoop p p = 1 := by
  exact Path.Homotopic.Quotient.trans_symm p

/-- Actual cancellation of the middle reference path gives the transition cocycle. -/
theorem frameChangeLoop_comp {x : X} (p q r : Path.Homotopic.Quotient b x) :
    frameChangeLoop q r * frameChangeLoop p q = frameChangeLoop p r := by
  change (p.trans q.symm).trans (q.trans r.symm) = p.trans r.symm
  rw [Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc q.symm q,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- Pointwise changes of actual path frames give an explicit natural gauge.
No continuity of this pointwise gauge is asserted. -/
theorem representationTransport_change_frames (ρ : FundamentalGroup X b →* G)
    (p q : (x : X) → Path.Homotopic.Quotient b x) {x y : X}
    (γ : Path.Homotopic.Quotient x y) :
    ρ (frameChangeLoop (p y) (q y)) * representationTransport ρ p γ =
      representationTransport ρ q γ * ρ (frameChangeLoop (p x) (q x)) := by
  simp only [representationTransport, ← map_mul]
  apply congrArg ρ
  change (((p x).trans γ).trans (p y).symm).trans ((p y).trans (q y).symm) =
    ((p x).trans (q x).symm).trans (((q x).trans γ).trans (q y).symm)
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (p y).symm (p y),
    ← Path.Homotopic.Quotient.trans_assoc (q x).symm (q x)]
  simp only [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

end KnotHolonomy.Dots.Development.FlatCorrespondence
