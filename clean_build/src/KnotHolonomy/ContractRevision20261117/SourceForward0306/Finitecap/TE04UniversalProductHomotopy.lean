import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04UniversalProductInduction

/-! Exact source-only CP012. Genuine original product homotopy and
left/right inclusion-image preservation. Not historical AD07 H composed
with shAW; no import through AD07TE04. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.UniversalProduct
open TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

def originalK (X Y : TopCat.{0}) (i j : ℕ) :
    (chainComplexQ (actualProduct X Y)).X i ⟶ (chainComplexQ (actualProduct X Y)).X j :=
  if h : i + 1 = j then
    originalKAdj X Y i ≫ eqToHom (congrArg (chainComplexQ (actualProduct X Y)).X h)
  else 0

@[simp] theorem originalK_succ (X Y : TopCat.{0}) (i : ℕ) :
    originalK X Y i (i + 1) = originalKAdj X Y i := by
  simp [originalK]

theorem originalK_off (X Y : TopCat.{0}) (i j : ℕ) (h : i + 1 ≠ j) :
    originalK X Y i j = 0 := by simp [originalK, h]

/-- True id−shuffle AW homotopy on the actual old product chains. -/
def originalProductHomotopy (X Y : TopCat.{0}) :
    Homotopy (𝟙 (chainComplexQ (actualProduct X Y))) (originalShAWMap X Y) where
  hom := originalK X Y
  zero i j h := originalK_off X Y i j h
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add]
      simp [originalK_succ, originalKAdj_degreeZero, originalShAW_degreeZero]
    | succ i =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      simp only [originalK_succ]
      exact sub_eq_iff_eq_add.mp (original_unscaled_id_sub_shAW_succ i X Y z)

/-- Naturality in both original factor maps, in all homotopy slots. -/
theorem originalK_natural {X Y X' Y' : TopCat.{0}}
    (f : X ⟶ X') (g : Y ⟶ Y') (i j : ℕ) :
    (originalChainPush (actualProductMap f g)).f i ≫ originalK X' Y' i j =
      originalK X Y i j ≫ (originalChainPush (actualProductMap f g)).f j := by
  by_cases h : i + 1 = j
  · subst j
    simpa only [originalK_succ] using originalKAdj_natural f g i
  · simp [originalK_off _ _ i j h]

theorem originalK_preserves_actualImage {X Y X' Y' : TopCat.{0}}
    (f : X ⟶ X') (g : Y ⟶ Y') (i j : ℕ)
    (z : (chainComplexQ (actualProduct X' Y')).X i)
    (hz : z ∈ originalProductChainImage f g i) :
    originalK X' Y' i j z ∈ originalProductChainImage f g j := by
  rcases hz with ⟨w, hw⟩
  refine ⟨originalK X Y i j w, ?_⟩
  change (originalChainPush (actualProductMap f g)).f j (originalK X Y i j w) =
    originalK X' Y' i j z
  change (originalChainPush (actualProductMap f g)).f i w = z at hw
  rw [← hw]
  exact (congrArg
    (fun L : (chainComplexQ (actualProduct X Y)).X i ⟶
      (chainComplexQ (actualProduct X' Y')).X j => L w)
    (originalK_natural f g i j)).symm

theorem originalK_leftImage (X Y : TopCat.{0}) (A : Set X) (i j : ℕ)
    (z : (chainComplexQ (actualProduct X Y)).X i)
    (hz : z ∈ originalProductChainImage (originalSubspaceInclusion X A) (𝟙 Y) i) :
    originalK X Y i j z ∈ originalProductChainImage (originalSubspaceInclusion X A) (𝟙 Y) j :=
  originalK_preserves_actualImage (originalSubspaceInclusion X A) (𝟙 Y) i j z hz

theorem originalK_rightImage (X Y : TopCat.{0}) (B : Set Y) (i j : ℕ)
    (z : (chainComplexQ (actualProduct X Y)).X i)
    (hz : z ∈ originalProductChainImage (𝟙 X) (originalSubspaceInclusion Y B) i) :
    originalK X Y i j z ∈ originalProductChainImage (𝟙 X) (originalSubspaceInclusion Y B) j :=
  originalK_preserves_actualImage (𝟙 X) (originalSubspaceInclusion Y B) i j z hz

theorem originalK_pieceSupport (X Y : TopCat.{0}) (A : Set X) (B : Set Y) (i j : ℕ)
    (z : (chainComplexQ (actualProduct X Y)).X i) (hz : z ∈ originalProductPieceSupport X Y A B i) :
    originalK X Y i j z ∈ originalProductPieceSupport X Y A B j := by
  change z ∈ originalProductChainImage (originalSubspaceInclusion X A) (𝟙 Y) i ⊔
    originalProductChainImage (𝟙 X) (originalSubspaceInclusion Y B) i at hz
  rcases Submodule.mem_sup.mp hz with ⟨a, ha, b, hb, rfl⟩
  rw [map_add]
  have hA : originalProductChainImage (originalSubspaceInclusion X A) (𝟙 Y) j ≤
      originalProductPieceSupport X Y A B j := le_sup_left
  have hB : originalProductChainImage (𝟙 X) (originalSubspaceInclusion Y B) j ≤
      originalProductPieceSupport X Y A B j := le_sup_right
  exact (originalProductPieceSupport X Y A B j).add_mem
    (hA (originalK_leftImage X Y A i j a ha))
    (hB (originalK_rightImage X Y B i j b hb))

#print axioms originalProductHomotopy
#print axioms originalK_natural
#print axioms originalK_pieceSupport

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.UniversalProduct
