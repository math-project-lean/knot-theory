import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I01
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativePositiveWeights
open NativeCompactCore
universe u v
variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
structure BaseWeight (A : NativeAtlasData M) where
  val : M → ℝ
  pos : ∀ p, 0 < val p
  smooth : ∀ i, ContDiffOn ℝ ∞ (fun x => val (A.projection i x)) (A.domain i)

def reciprocal (w : BaseWeight A) : BaseWeight A where
  val := fun p => (w.val p)⁻¹
  pos := fun p => inv_pos.mpr (w.pos p)
  smooth := fun i => (w.smooth i).inv (fun x _ => ne_of_gt (w.pos _))

variable {F : A.Chart → Type v} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable (R : NativeLinearTransport A F)
def multiply (w : BaseWeight A) (s : Core A F R) : Core A F R := by
  refine ⟨fun i x => w.val (A.projection i x) • s.val i x, ?_, ⟨?_,?_⟩, ?_, ?_⟩
  · intro i; exact (w.smooth i).smul (s.property.1 i)
  · intro i g x hx; dsimp only
    rw [A.deck_projection i g x hx,s.property.2.1.1 i g x hx,map_smul]
  · intro a x hx; dsimp only
    rw [A.arrow_projection a x hx,s.property.2.1.2 a x hx,map_smul]
  · obtain ⟨K,hK,h⟩ := s.property.2.2.1
    refine ⟨K,hK,?_⟩
    intro i x hx hKx; dsimp only; rw [h i x hx hKx,smul_zero]
  · intro i x hx; dsimp only; rw [s.property.2.2.2 i x hx,smul_zero]

def coreEquiv (w : BaseWeight A) : Core A F R ≃ₗ[ℝ] Core A F R where
  toFun := multiply R w
  invFun := multiply R (reciprocal w)
  left_inv s := by
    apply NativeCompactCore.ext; intro i x
    change (w.val _)⁻¹ • (w.val _ • _) = _
    rw [smul_smul,inv_mul_cancel₀ (ne_of_gt (w.pos _)),one_smul]
  right_inv s := by
    apply NativeCompactCore.ext; intro i x
    change w.val _ • ((w.val _)⁻¹ • _) = _
    rw [smul_smul,mul_inv_cancel₀ (ne_of_gt (w.pos _)),one_smul]
  map_add' s t := by
    apply NativeCompactCore.ext; intro i x; exact smul_add _ _ _
  map_smul' c s := by
    apply NativeCompactCore.ext; intro i x; exact smul_comm _ _ _

#print axioms coreEquiv
end NativePositiveWeights
end KnotHolonomy.ContractRevision20261117.SourceForward0306
