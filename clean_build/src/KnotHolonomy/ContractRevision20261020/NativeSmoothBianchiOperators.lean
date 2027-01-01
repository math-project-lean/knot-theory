import KnotHolonomy.ContractRevision20261020.NativeCovariantVariationBridge
import KnotHolonomy.ContractRevision20261020.NativeCurvatureUniqueness
import Mathlib.Tactic.NoncommRing

/-! The Cartan Bianchi identity for the SAME original connection Aref+a.
Its directional operators act on genuine smooth original sections. Their
linearity is proved from the actual covariant derivative, and the bracket
is the actual manifold Lie bracket. Endomorphism algebra is used only after
these identifications; no replacement connection or assigned curvature is
introduced. The final theorem is stated with the original Cartan action. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open NativeCovariantCalculus NativeCurvatureUniqueness

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
local instance nativeBianchiSecondSmoothness :
    IsManifold (𝓡 4) (minSmoothness ℝ 2) (ASDGeometry.Complement G) := by
  simpa only [minSmoothness_of_isRCLikeNormedField] using
    (inferInstance : IsManifold (𝓡 4) 2 (ASDGeometry.Complement G))
local instance nativeBianchiThirdSmoothness :
    IsManifold (𝓡 4) (minSmoothness ℝ 3) (ASDGeometry.Complement G) := by
  simpa only [minSmoothness_of_isRCLikeNormedField] using
    (inferInstance : IsManifold (𝓡 4) 3 (ASDGeometry.Complement G))

/-- A bundled genuine smooth field on the same original complement. -/
abbrev SmoothField :=
  ContMDiffSection (𝓡 4) (Model 4) ∞ (TangentSpace (𝓡 4) (M := ASDGeometry.Complement G))

/-- The original manifold Lie bracket, bundled using its actual smoothness. -/
def smoothLieBracket (X Y : SmoothField (G := G)) : SmoothField (G := G) where
  toFun := _root_.VectorField.mlieBracket (𝓡 4) X Y
  contMDiff_toFun := by
    letI nativeBianchiSmoothSuccessor : IsManifold (𝓡 4) (∞ + 1)
        (ASDGeometry.Complement G) := by
      simpa using (inferInstance : IsManifold (𝓡 4) ∞ (ASDGeometry.Complement G))
    intro q
    exact (X.contMDiff q).mlieBracket_vectorField
      (m := (⊤ : ℕ∞)) (n := (⊤ : ℕ∞)) (Y.contMDiff q) (by simp)

theorem smoothLieBracket_apply (X Y : SmoothField (G := G))
    (q : ASDGeometry.Complement G) :
    smoothLieBracket X Y q = _root_.VectorField.mlieBracket (𝓡 4) X Y q := rfl

theorem smoothLieBracket_swap (X Y : SmoothField (G := G)) :
    smoothLieBracket X Y = -smoothLieBracket Y X := by
  apply ContMDiffSection.ext
  intro q
  exact _root_.VectorField.mlieBracket_swap_apply

/-- Jacobi for the actual smooth manifold fields, in Leibniz form. -/
theorem smoothLieBracket_leibniz (X Y Z : SmoothField (G := G)) :
    smoothLieBracket X (smoothLieBracket Y Z) =
      smoothLieBracket (smoothLieBracket X Y) Z +
        smoothLieBracket Y (smoothLieBracket X Z) := by
  apply ContMDiffSection.ext
  intro q
  exact _root_.VectorField.leibniz_identity_mlieBracket_apply
    ((X.contMDiff q).of_le (by simp)) ((Y.contMDiff q).of_le (by simp))
    ((Z.contMDiff q).of_le (by simp))

variable (E : ASDSectors.FramedSU2Bundle.{u} d G)
local instance nativeBianchiOriginalBundle :
    ContMDiffVectorBundle ∞ ASDSectors.SU2Model E.Fiber (𝓡 4) := originalSmoothBundle E

/-- Genuine smooth sections of the original rank-two bundle. -/
abbrev SmoothOriginal := ContMDiffSection (𝓡 4) ASDSectors.SU2Model ∞ E.Fiber

/-- The regularity needed to compose the literal directional actions.
The perturbed original connection supplies this property below. -/
def SmoothContractions (B : E.NativeConnection) : Prop :=
  ∀ (X : SmoothField (G := G)) (s : SmoothOriginal E),
    ASDAdjoint.SmoothOriginalSection E (fun q => B s q (X q))

/-- The original native directional action, linear in the actual smooth
field and in the actual smooth section. No derivative is applied to a
rough section in constructing this operator. -/
def smoothAlong (B : E.NativeConnection) (hB : SmoothContractions E B) :
    SmoothField (G := G) →ₗ[ℝ] Module.End ℝ (SmoothOriginal E) where
  toFun X :=
    { toFun s := ⟨fun q => B s q (X q), hB X s⟩
      map_add' s t := by
        apply ContMDiffSection.ext
        intro q
        exact originalConnection_add_apply E B s t s.contMDiff t.contMDiff q (X q)
      map_smul' r s := by
        apply ContMDiffSection.ext
        intro q
        exact originalConnection_smul_apply E B r s s.contMDiff q (X q) }
  map_add' X Y := by
    apply LinearMap.ext
    intro s
    apply ContMDiffSection.ext
    intro q
    exact map_add (B s q) (X q) (Y q)
  map_smul' r X := by
    apply LinearMap.ext
    intro s
    apply ContMDiffSection.ext
    intro q
    exact map_smul (B s q) r (X q)

theorem smoothAlong_apply (B : E.NativeConnection) (hB : SmoothContractions E B)
    (X : SmoothField (G := G)) (s : SmoothOriginal E) (q : ASDGeometry.Complement G) :
    smoothAlong E B hB X s q = B s q (X q) := rfl

/-- This operator is the literal Cartan curvature on the same original
smooth section space, as the following evaluation theorem verifies. -/
def smoothCurvatureOperator (B : E.NativeConnection) (hB : SmoothContractions E B)
    (X Y : SmoothField (G := G)) : Module.End ℝ (SmoothOriginal E) :=
  smoothAlong E B hB X * smoothAlong E B hB Y -
    smoothAlong E B hB Y * smoothAlong E B hB X -
      smoothAlong E B hB (smoothLieBracket X Y)

theorem smoothCurvatureOperator_apply
    (B : E.NativeConnection) (hB : SmoothContractions E B)
    (X Y : SmoothField (G := G)) (s : SmoothOriginal E) (q : ASDGeometry.Complement G) :
    smoothCurvatureOperator E B hB X Y s q =
      ASDClosedGraph.nativeCurvatureAction E B X Y s q := rfl

/-- Endomorphism Jacobi and the actual manifold Jacobi prove Bianchi
for these SAME directional and Cartan operators. -/
theorem smoothCurvatureOperator_bianchi
    (B : E.NativeConnection) (hB : SmoothContractions E B)
    (X Y Z : SmoothField (G := G)) :
    (smoothAlong E B hB X * smoothCurvatureOperator E B hB Y Z -
        smoothCurvatureOperator E B hB Y Z * smoothAlong E B hB X) -
      (smoothAlong E B hB Y * smoothCurvatureOperator E B hB X Z -
        smoothCurvatureOperator E B hB X Z * smoothAlong E B hB Y) +
      (smoothAlong E B hB Z * smoothCurvatureOperator E B hB X Y -
        smoothCurvatureOperator E B hB X Y * smoothAlong E B hB Z) -
      smoothCurvatureOperator E B hB (smoothLieBracket X Y) Z +
      smoothCurvatureOperator E B hB (smoothLieBracket X Z) Y -
      smoothCurvatureOperator E B hB (smoothLieBracket Y Z) X = 0 := by
  let D := smoothAlong E B hB
  have hJ := congrArg D (smoothLieBracket_leibniz X Y Z)
  rw [map_add] at hJ
  calc
    _ = D (smoothLieBracket (smoothLieBracket X Y) Z) -
        D (smoothLieBracket (smoothLieBracket X Z) Y) +
        D (smoothLieBracket (smoothLieBracket Y Z) X) := by
      dsimp only [smoothCurvatureOperator, D]
      noncomm_ring
    _ = 0 := by
      rw [smoothLieBracket_swap (smoothLieBracket X Z) Y,
        smoothLieBracket_swap (smoothLieBracket Y Z) X, map_neg, map_neg, hJ]
      abel

/-- Bianchi written entirely in the ORIGINAL native Cartan action on
the original tests. Bundling the operators has not changed this equation. -/
theorem nativeConnection_bianchi_action
    (B : E.NativeConnection) (hB : SmoothContractions E B)
    (X Y Z : SmoothField (G := G)) (s : SmoothOriginal E) (q : ASDGeometry.Complement G) :
    (B (fun p => ASDClosedGraph.nativeCurvatureAction E B Y Z s p) q (X q) -
        ASDClosedGraph.nativeCurvatureAction E B Y Z (fun p => B s p (X p)) q) -
      (B (fun p => ASDClosedGraph.nativeCurvatureAction E B X Z s p) q (Y q) -
        ASDClosedGraph.nativeCurvatureAction E B X Z (fun p => B s p (Y p)) q) +
      (B (fun p => ASDClosedGraph.nativeCurvatureAction E B X Y s p) q (Z q) -
        ASDClosedGraph.nativeCurvatureAction E B X Y (fun p => B s p (Z p)) q) -
      ASDClosedGraph.nativeCurvatureAction E B (_root_.VectorField.mlieBracket (𝓡 4) X Y) Z s q +
      ASDClosedGraph.nativeCurvatureAction E B (_root_.VectorField.mlieBracket (𝓡 4) X Z) Y s q -
      ASDClosedGraph.nativeCurvatureAction E B (_root_.VectorField.mlieBracket (𝓡 4) Y Z) X s q = 0 := by
  have h := congrArg (fun L : Module.End ℝ (SmoothOriginal E) => L s q)
    (smoothCurvatureOperator_bianchi E B hB X Y Z)
  change _ = (0 : E.Fiber q) at h
  exact h

variable (J : ASDAdjoint.Geometry E) (Aref : E.SmoothConnection)

include J in
/-- Actual regularity of Aref+a supplies all smooth compositions used by
the Bianchi operator proof; this is derived from the SAME original a. -/
theorem perturbedConnection_smoothContractions
    (a : ASDAdjoint.CovariantTensor E 1)
    (ha : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a) :
    SmoothContractions E (ASDAdjoint.addToConnection E Aref.val a) := by
  intro X s
  exact originalPerturbedCovariantContraction_smooth E J Aref a ha s s.contMDiff X X.contMDiff

include J in
/-- The actual same-connection Bianchi identity needed for the original
core sequence. Every input is a genuine smooth original tensor or test. -/
theorem nativePerturbedCartan_bianchi_action
    (a : ASDAdjoint.CovariantTensor E 1)
    (ha : letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a)
    (X Y Z : ASDConfiguration.VectorField (G := G))
    (hX : ASDConfiguration.SmoothVectorField X) (hY : ASDConfiguration.SmoothVectorField Y)
    (hZ : ASDConfiguration.SmoothVectorField Z)
    (s : ASDAdjoint.OriginalSection E) (hs : ASDAdjoint.SmoothOriginalSection E s)
    (q : ASDGeometry.Complement G) :
    let B := ASDAdjoint.addToConnection E Aref.val a
    (B (fun p => ASDClosedGraph.nativeCurvatureAction E B Y Z s p) q (X q) -
        ASDClosedGraph.nativeCurvatureAction E B Y Z (fun p => B s p (X p)) q) -
      (B (fun p => ASDClosedGraph.nativeCurvatureAction E B X Z s p) q (Y q) -
        ASDClosedGraph.nativeCurvatureAction E B X Z (fun p => B s p (Y p)) q) +
      (B (fun p => ASDClosedGraph.nativeCurvatureAction E B X Y s p) q (Z q) -
        ASDClosedGraph.nativeCurvatureAction E B X Y (fun p => B s p (Z p)) q) -
      ASDClosedGraph.nativeCurvatureAction E B (_root_.VectorField.mlieBracket (𝓡 4) X Y) Z s q +
      ASDClosedGraph.nativeCurvatureAction E B (_root_.VectorField.mlieBracket (𝓡 4) X Z) Y s q -
      ASDClosedGraph.nativeCurvatureAction E B (_root_.VectorField.mlieBracket (𝓡 4) Y Z) X s q = 0 := by
  exact nativeConnection_bianchi_action E (ASDAdjoint.addToConnection E Aref.val a)
    (perturbedConnection_smoothContractions E J Aref a ha)
    (⟨X, hX⟩ : SmoothField (G := G)) (⟨Y, hY⟩ : SmoothField (G := G))
    (⟨Z, hZ⟩ : SmoothField (G := G)) (⟨s, hs⟩ : SmoothOriginal E) q

end KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
