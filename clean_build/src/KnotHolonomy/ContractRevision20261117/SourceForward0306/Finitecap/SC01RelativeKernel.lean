import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01LinearQuotients
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
universe u
variable {V W : ℕ → Type u}
variable [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
variable [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
variable (D : ∀ k, V k →ₗ[ℂ] V (k+1)) (E : ∀ k, W k →ₗ[ℂ] W (k+1))
variable (tr : ∀ k, V k →ₗ[ℂ] W k)
variable (htr : ∀ k, (E k).comp (tr k) = (tr (k+1)).comp (D k))

abbrev Relative (k : ℕ) := LinearMap.ker (tr k)

def relativeD (k : ℕ) : Relative tr k →ₗ[ℂ] Relative tr (k+1) :=
  ((D k).comp (Relative tr k).subtype).codRestrict (Relative tr (k+1)) (fun v => by
    change tr (k+1) (D k v.val) = 0
    rw [← show E k (tr k v.val) = tr (k+1) (D k v.val) from LinearMap.congr_fun (htr k) v.val]
    have hv : tr k v.val = 0 := v.property
    rw [hv, map_zero])

@[simp] theorem relativeD_val (k : ℕ) (v : Relative tr k) :
    (relativeD D E tr htr k v).val = D k v.val := rfl

theorem relativeD_square (hD : ∀ k, (D (k+1)).comp (D k) = 0) (k : ℕ) :
    (relativeD D E tr htr (k+1)).comp (relativeD D E tr htr k) = 0 := by
  ext v : 1
  apply Subtype.ext
  exact LinearMap.congr_fun (hD k) v.val

theorem relativeInclusion_cochain (k : ℕ) :
    (D k).comp (Relative tr k).subtype =
      ((Relative tr (k+1)).subtype).comp (relativeD D E tr htr k) := rfl

def relativeForgetH (hD : ∀ k, (D (k+1)).comp (D k) = 0) (k : ℕ) :
    Cohomology (relativeD D E tr htr) (relativeD_square D E tr htr hD) k →ₗ[ℂ]
      Cohomology D hD k :=
  inducedCohomologyMap (relativeD D E tr htr) D (relativeD_square D E tr htr hD)
    hD (fun k => (Relative tr k).subtype) (relativeInclusion_cochain D E tr htr) k

theorem relativeForgetH_mk (hD : ∀ k, (D (k+1)).comp (D k) = 0) (k : ℕ)
    (v : Cycles (relativeD D E tr htr) k) :
    relativeForgetH D E tr htr hD k ((Boundaries _ (relativeD_square D E tr htr hD) k).mkQ v) =
      (Boundaries D hD k).mkQ
        (cycleMap (relativeD D E tr htr) D (fun k => (Relative tr k).subtype)
          (relativeInclusion_cochain D E tr htr) k v) := rfl

#print axioms relativeForgetH_mk
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
