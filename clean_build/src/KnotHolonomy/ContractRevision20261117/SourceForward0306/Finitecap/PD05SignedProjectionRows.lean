import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05SignedQuotientExact
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
variable {V A B C D : Type*} [AddCommGroup V] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup D] [Module ℚ V] [Module ℚ A] [Module ℚ B] [Module ℚ C] [Module ℚ D]
variable (pA : V →ₗ[ℚ] A) (pB : V →ₗ[ℚ] B) (pC : V →ₗ[ℚ] C) (pD : V →ₗ[ℚ] D)
variable (a : A →ₗ[ℚ] B) (b : A →ₗ[ℚ] C) (u : B →ₗ[ℚ] D) (v : C →ₗ[ℚ] D)
variable (ha : a.comp pA = pB) (hb : b.comp pA = pC) (hu : u.comp pB = pD) (hv : v.comp pC = pD)

include ha hb in
theorem signed_projection_inj (sA : Surjective pA) (kInf : pA.ker = pB.ker ⊓ pC.ker) :
    Injective (a.prod (-b)) := by
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨q,rfl⟩ := sA x
  have e := LinearMap.mem_ker.mp hx
  change (a (pA q), -b (pA q)) = (0,0) at e
  have xB := (LinearMap.congr_fun ha q).symm.trans (congrArg Prod.fst e)
  have xC := (LinearMap.congr_fun hb q).symm.trans (neg_eq_zero.mp (congrArg Prod.snd e))
  have h : q ∈ pA.ker := kInf.symm ▸ ⟨LinearMap.mem_ker.mpr xB,LinearMap.mem_ker.mpr xC⟩
  simpa using LinearMap.mem_ker.mp h

include hu in
theorem summing_projection_surj (sD : Surjective pD) : Surjective (u.coprod v) := by
  intro x
  obtain ⟨q,rfl⟩ := sD x
  refine ⟨(pB q,0),?_⟩
  change u (pB q) + v 0 = _
  rw [map_zero,add_zero]
  exact LinearMap.congr_fun hu q

include ha hb hu hv in
theorem signed_projection_exact (sB : Surjective pB) (sC : Surjective pC)
    (kSup : pD.ker = pB.ker ⊔ pC.ker) (z : B × C) (hz : (u.coprod v) z = 0) :
    ∃ w, (a.prod (-b)) w = z := by
  obtain ⟨r,hr⟩ := sB z.1
  obtain ⟨s,hs⟩ := sC z.2
  obtain rfl : (pB r,pC s) = z := Prod.ext hr hs
  change u (pB r) + v (pC s) = 0 at hz
  rw [show u (pB r) = pD r from LinearMap.congr_fun hu r,
      show v (pC s) = pD s from LinearMap.congr_fun hv s,←map_add] at hz
  have h : r+s ∈ pB.ker ⊔ pC.ker := kSup ▸ LinearMap.mem_ker.mpr hz
  obtain ⟨k,hk,l,hl,hkl⟩ := Submodule.mem_sup.mp h
  refine ⟨pA (r-k),?_⟩
  change (a (pA (r-k)),-b (pA (r-k))) = (pB r,pC s)
  rw [show a (pA (r-k)) = pB (r-k) from LinearMap.congr_fun ha _,
      show b (pA (r-k)) = pC (r-k) from LinearMap.congr_fun hb _]
  apply Prod.ext
  · change pB (r-k) = pB r
    rw [map_sub,LinearMap.mem_ker.mp hk,sub_zero]
  · change -pC (r-k) = pC s
    have ht : r-k = l-s := by
      calc
        r-k = (r+s)-(k+s) := by abel
        _ = (k+l)-(k+s) := by rw [hkl]
        _ = l-s := by abel
    rw [ht,map_sub,LinearMap.mem_ker.mp hl,zero_sub,neg_neg]

#print axioms signed_projection_inj
#print axioms summing_projection_surj
#print axioms signed_projection_exact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
