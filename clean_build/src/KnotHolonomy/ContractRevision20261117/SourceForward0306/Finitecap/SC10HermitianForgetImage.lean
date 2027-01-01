import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC04
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable (j : V →ₗ[ℂ] W) (B : V →ₛₗ[starRingEnd ℂ] (W →ₗ[ℂ] ℂ))

private def rangeLift (w : LinearMap.range j) : V := Classical.choose w.property
private theorem rangeLift_eq (w : LinearMap.range j) : j (rangeLift j w) = w.val :=
  Classical.choose_spec w.property

/-- Hermitian symmetry on the diagonal restriction forces the first slot to be
insensitive to the actual kernel as well. No nondegeneracy is used. -/
theorem image_first_independent (h : ∀ a b, B a (j b) = star (B b (j a)))
    {a a' : V} (ha : j a = j a') (z : LinearMap.range j) : B a z.val = B a' z.val := by
  obtain ⟨c,hc⟩ := z.property
  rw [← hc,h a c,ha,← h a' c]

/-- Sesquilinear Hermitian form on the literal submodule image, not a formal
quotient whose relation is assumed to be the desired one. -/
def originalImageForm (h : ∀ a b, B a (j b) = star (B b (j a))) :
    LinearMap.range j →ₛₗ[starRingEnd ℂ] (LinearMap.range j →ₗ[ℂ] ℂ) where
  toFun v := (B (rangeLift j v)).comp (LinearMap.range j).subtype
  map_add' v w := by
    apply LinearMap.ext
    intro z
    change B (rangeLift j (v+w)) z.val = B (rangeLift j v) z.val + B (rangeLift j w) z.val
    have H : j (rangeLift j (v+w)) = j (rangeLift j v + rangeLift j w) := by
      rw [rangeLift_eq,map_add,rangeLift_eq,rangeLift_eq]; rfl
    rw [image_first_independent j B h H z, map_add, LinearMap.add_apply]
  map_smul' t v := by
    apply LinearMap.ext
    intro z
    change B (rangeLift j (t • v)) z.val = star t * B (rangeLift j v) z.val
    have H : j (rangeLift j (t • v)) = j (t • rangeLift j v) := by
      rw [rangeLift_eq,map_smul,rangeLift_eq]; rfl
    rw [image_first_independent j B h H z]
    exact congrArg (fun q : W →ₗ[ℂ] ℂ => q z.val) (map_smulₛₗ B t (rangeLift j v))

theorem originalImageForm_read (h : ∀ a b, B a (j b) = star (B b (j a)))
    (a : V) (v w : LinearMap.range j) (ha : j a = v.val) :
    originalImageForm j B h v w = B a w.val :=
  image_first_independent j B h ((rangeLift_eq j v).trans ha.symm) w

theorem originalImageForm_hermitian (h : ∀ a b, B a (j b) = star (B b (j a)))
    (v w : LinearMap.range j) : originalImageForm j B h v w = star (originalImageForm j B h w v) := by
  obtain ⟨a,ha⟩ := v.property
  obtain ⟨b,hb⟩ := w.property
  rw [originalImageForm_read j B h a v w ha, originalImageForm_read j B h b w v hb,←ha,←hb]
  exact h a b

#print axioms originalImageForm
#print axioms originalImageForm_read
#print axioms originalImageForm_hermitian
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
