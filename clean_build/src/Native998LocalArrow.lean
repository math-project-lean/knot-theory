import Native998Arrow
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07Reentry998
universe u v w
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {ι:Type v} {M:Type w} {domain:ι→Set E} {projection:ι→E→M}
namespace Native950Arrow
/-- Restrict an actual smooth local map to the registered source and target domains.
All premises concern this supplied map and this supplied open restriction. -/
def ofLocalMap (i j:ι) (P:OpenPartialHomeomorph E E) (U:Set E)
 (src:U⊆domain i) (tgt:∀x∈U,P x∈domain j)
 (fw:ContDiffOn ℝ ∞ P U) (bw:ContDiffOn ℝ ∞ P.symm (P '' U))
 (eq:∀x∈U,projection j (P x)=projection i x)
 (pos:∀x∈U,0<(fderiv ℝ P x).det) : Native950Arrow domain projection where
 sourceChart:=i
 targetChart:=j
 map:=P.restr U
 source_subset:=fun _ hx=>src (interior_subset hx.2)
 target_subset:=by
  intro y hy
  have h:=tgt (P.symm y) (interior_subset hy.2)
  rwa [P.right_inv hy.1] at h
 smooth:=fw.mono (fun _ hx=>interior_subset hx.2)
 smooth_inverse:=by
  apply bw.mono
  intro y hy
  exact ⟨P.symm y,interior_subset hy.2,P.right_inv hy.1⟩
 projection_eq:=fun x hx=>eq x (interior_subset hx.2)
 orientation:=fun x hx=>pos x (interior_subset hx.2)

theorem ofLocalMap_domain (i j:ι) (P:OpenPartialHomeomorph E E) (U:Set E)
 (sub:U⊆P.source) (src:U⊆domain i) (tgt:∀x∈U,P x∈domain j)
 (fw:ContDiffOn ℝ ∞ P U) (bw:ContDiffOn ℝ ∞ P.symm (P '' U))
 (eq:∀x∈U,projection j (P x)=projection i x)
 (pos:∀x∈U,0<(fderiv ℝ P x).det) (oU:IsOpen U) :
 (ofLocalMap i j P U src tgt fw bw eq pos).map.source=U :=by
 change P.source∩interior U=U
 rw [oU.interior_eq]
 exact inter_eq_right.mpr sub
end Native950Arrow
#print axioms Native950Arrow.ofLocalMap
#print axioms Native950Arrow.ofLocalMap_domain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07Reentry998
