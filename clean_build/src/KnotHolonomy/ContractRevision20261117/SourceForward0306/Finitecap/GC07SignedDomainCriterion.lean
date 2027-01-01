import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07ExactCapZeroCollarMetric
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
open GC01
theorem signed_domain_criterion {A : Type*} [TopologicalSpace A] (B : Set A) (r : ℝ)
    (γ : A × ℝ → A) (Φ : OpenPartialHomeomorph (Double B) (B × ℝ))
    (tar : Φ.target = (univ : Set B) ×ˢ Ioo (-r) r)
    (zero : ∀ b : B, γ (b.val,0) = b.val)
    (read : ∀ (b : B) (s : Bool) t, t ∈ Ico 0 r → Φ (inclusion B s (γ (b.val,t))) = (b,signedNormal s t))
    (inv : ∀ z ∈ Φ.target, Φ.symm z = inclusion B (if 0 ≤ z.2 then true else false) (γ (z.1.val,|z.2|)))
    (q : Double B) (hq : q ∈ Φ.source) :
    (q ∈ range (inclusion B true) ↔ 0 ≤ (Φ q).2) ∧
    (q ∈ inclusion B true '' Bᶜ ↔ 0 < (Φ q).2) := by
  let b := (Φ q).1
  let t := (Φ q).2
  have ht : t ∈ Ioo (-r) r := by have h := Φ.map_source hq; rw [tar] at h; exact h.2
  have eq : q = inclusion B (if 0 ≤ t then true else false) (γ (b.val,|t|)) :=
    (Φ.left_inv hq).symm.trans (inv _ (Φ.map_source hq))
  have notB (u : ℝ) (hu : 0 < u) (ur : u < r) : γ (b.val,u) ∉ B := by
    intro hb
    have hh := (seam_eq_iff B _ _).mpr ⟨rfl,hb⟩
    have e := congrArg (fun p => (Φ p).2) hh
    change (Φ (inclusion B true (γ (b.val,u)))).2 = (Φ (inclusion B false (γ (b.val,u)))).2 at e
    rw [read b true u ⟨hu.le,ur⟩,read b false u ⟨hu.le,ur⟩] at e
    simp [signedNormal] at e
    linarith
  rcases lt_trichotomy t 0 with hn|hz|hp
  · rw [if_neg hn.not_ge,abs_of_neg hn] at eq
    have no : q ∉ range (inclusion B true) := by
      rintro ⟨a,ha⟩
      obtain ⟨e,hb⟩ := (seam_eq_iff B _ _).mp (ha.trans eq)
      exact notB (-t) (by linarith) (by linarith [ht.1]) (e ▸ hb)
    exact ⟨iff_of_false no hn.not_ge,iff_of_false (fun ⟨a,_,ha⟩ => no ⟨a,ha⟩) hn.not_gt⟩
  · rw [hz] at eq
    simp only [le_refl,if_true,abs_zero,zero] at eq
    have no : q ∉ inclusion B true '' Bᶜ := by
      rintro ⟨a,ha,haq⟩
      have e := inclusion_injective B true (haq.trans eq)
      exact ha (e ▸ b.property)
    exact ⟨iff_of_true ⟨b.val,eq.symm⟩ hz.ge,iff_of_false no (not_lt.mpr hz.le)⟩
  · rw [if_pos hp.le,abs_of_pos hp] at eq
    exact ⟨iff_of_true ⟨_,eq.symm⟩ hp.le,iff_of_true ⟨_,notB t hp ht.2,eq.symm⟩ hp⟩
#print axioms signed_domain_criterion
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
