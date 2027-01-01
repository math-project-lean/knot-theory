import TE03PureAWProductSupportTotalNaturality
import TE03PureShuffleProductSupportTotal

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

/-- Exact chain image of the product of the two literal topological maps. -/
def originalProductChainImage {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y')
    (n : ℕ) : Submodule ℚ ((chainComplexQ (actualProduct X' Y')).X n) :=
  LinearMap.range ((originalChainPush (actualProductMap f g)).f n).hom

/-- Exact image of the literal tensor of the two original chain maps. -/
def originalTotalTensorImage {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y')
    (n : ℕ) : Submodule ℚ (awTotal X' Y' n) :=
  LinearMap.range (originalTotalTensorPush f g n).hom

theorem actualAWChainMap_productImage {X X' Y Y' : TopCat.{0}}
    (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ)
    (z : (chainComplexQ (actualProduct X' Y')).X n)
    (hz : z ∈ originalProductChainImage f g n) :
    (actualAWChainMap X' Y').f n z ∈ originalTotalTensorImage f g n := by
  rcases hz with ⟨w, hw⟩
  change (originalChainPush (actualProductMap f g)).f n w = z at hw
  subst z
  rw [actualAWChainMap_f]
  refine ⟨awTotalMap X Y n w, ?_⟩
  exact (congrArg (fun k : (chainComplexQ (actualProduct X Y)).X n ⟶ awTotal X' Y' n => k w)
    (awTotalMap_naturality f g n)).symm

theorem actualShuffleChainMap_tensorImage {X X' Y Y' : TopCat.{0}}
    (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ)
    (z : awTotal X' Y' n) (hz : z ∈ originalTotalTensorImage f g n) :
    (actualShuffleChainMap X' Y').f n z ∈ originalProductChainImage f g n := by
  rcases hz with ⟨w, hw⟩
  change originalTotalTensorPush f g n w = z at hw
  subst z
  refine ⟨(actualShuffleChainMap X Y).f n w, ?_⟩
  exact congrArg (fun k : awTotal X Y n ⟶ (chainComplexQ (actualProduct X' Y')).X n => k w)
    (actualShuffleChainMap_chainPush f g n)

/-- Sum of the two product PIECE images, rather than chains on an
unsubdivided set union. Neither a simplex straddling the two pieces
nor any arbitrary replacement of the carrier is inserted. -/
def originalProductPieceSupport (X Y : TopCat.{0}) (A : Set X) (B : Set Y) (n : ℕ) :
    Submodule ℚ ((chainComplexQ (actualProduct X Y)).X n) :=
  originalProductChainImage (originalSubspaceInclusion X A) (𝟙 Y) n ⊔
  originalProductChainImage (𝟙 X) (originalSubspaceInclusion Y B) n

def originalTensorPieceSupport (X Y : TopCat.{0}) (A : Set X) (B : Set Y) (n : ℕ) :
    Submodule ℚ (awTotal X Y n) :=
  originalTotalTensorImage (originalSubspaceInclusion X A) (𝟙 Y) n ⊔
  originalTotalTensorImage (𝟙 X) (originalSubspaceInclusion Y B) n

/-- Checked AW factors through each actual piece and preserves their
chain-image sum on the genuine original complex in every grade. -/
theorem actualAWChainMap_preserves_productPieceSupport (X Y : TopCat.{0})
    (A : Set X) (B : Set Y) (n : ℕ)
    (z : (chainComplexQ (actualProduct X Y)).X n)
    (hz : z ∈ originalProductPieceSupport X Y A B n) :
    (actualAWChainMap X Y).f n z ∈ originalTensorPieceSupport X Y A B n := by
  change z ∈ originalProductChainImage (originalSubspaceInclusion X A) (𝟙 Y) n ⊔
    originalProductChainImage (𝟙 X) (originalSubspaceInclusion Y B) n at hz
  rcases Submodule.mem_sup.mp hz with ⟨u,hu,v,hv,rfl⟩
  rw [actualAWChainMap_f]
  change (awTotalMap X Y n).hom (u+v) ∈
    originalTotalTensorImage (originalSubspaceInclusion X A) (𝟙 Y) n ⊔
    originalTotalTensorImage (𝟙 X) (originalSubspaceInclusion Y B) n
  rw [map_add]
  have hu' := actualAWChainMap_productImage (originalSubspaceInclusion X A) (𝟙 Y) n u hu
  have hv' := actualAWChainMap_productImage (𝟙 X) (originalSubspaceInclusion Y B) n v hv
  rw [actualAWChainMap_f] at hu' hv'
  exact Submodule.mem_sup.mpr ⟨_, hu', _, hv', rfl⟩

/-- Checked signed shuffle preserves the same actual product pieces
in the opposite direction, on all actual original tensor chains. -/
theorem actualShuffleChainMap_preserves_tensorPieceSupport (X Y : TopCat.{0})
    (A : Set X) (B : Set Y) (n : ℕ)
    (z : awTotal X Y n) (hz : z ∈ originalTensorPieceSupport X Y A B n) :
    (actualShuffleChainMap X Y).f n z ∈ originalProductPieceSupport X Y A B n := by
  change z ∈ originalTotalTensorImage (originalSubspaceInclusion X A) (𝟙 Y) n ⊔
    originalTotalTensorImage (𝟙 X) (originalSubspaceInclusion Y B) n at hz
  rcases Submodule.mem_sup.mp hz with ⟨u,hu,v,hv,rfl⟩
  rw [actualShuffleChainMap_f]
  change (shuffleTotalMap X Y n).hom (u+v) ∈
    originalProductChainImage (originalSubspaceInclusion X A) (𝟙 Y) n ⊔
    originalProductChainImage (𝟙 X) (originalSubspaceInclusion Y B) n
  rw [map_add]
  have hu' := actualShuffleChainMap_tensorImage (originalSubspaceInclusion X A) (𝟙 Y) n u hu
  have hv' := actualShuffleChainMap_tensorImage (𝟙 X) (originalSubspaceInclusion Y B) n v hv
  rw [actualShuffleChainMap_f] at hu' hv'
  exact Submodule.mem_sup.mpr ⟨_, hu', _, hv', rfl⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
