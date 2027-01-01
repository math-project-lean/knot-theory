import Incoming809PhysicalV2
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809
noncomputable section
set_option autoImplicit false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing809
variable {M N:Type*} [TopologicalSpace M] [TopologicalSpace N]

omit [TopologicalSpace M] in
theorem actual962_mod_iterate (h:M→M) (n:ℕ) (hp:∀q,h^[n] q=q) (j:ℕ):
 h^[j%n]=h^[j]:=by
 have idn:h^[n]=id:=funext hp
 have idm:h^[n*(j/n)]=id:=by rw [Function.iterate_mul,idn,Function.iterate_id]
 calc h^[j%n] = h^[j%n+n*(j/n)] := by rw [Function.iterate_add,idm,Function.comp_id]
      _=h^[j]:=by rw [Nat.mod_add_div]

def actual962Window (h:M→M) (n:ℕ) (U:Set M):Set M:=⋂ j:Fin n, (h^[j.val])⁻¹' U

omit [TopologicalSpace M] in
theorem actual962_mem_window (h:M→M) (n:ℕ) (U:Set M) (q:M):
 q∈actual962Window h n U ↔ ∀j:Fin n,h^[j.val] q∈U:=by simp [actual962Window]

theorem actual962_window_open (h:M→M) (hc:Continuous h) (n:ℕ) (U:Set M) (ho:IsOpen U):
 IsOpen (actual962Window h n U):=isOpen_iInter_of_finite (fun j=>ho.preimage (hc.iterate j.val))

omit [TopologicalSpace M] in
theorem actual962_window_subset (h:M→M) {n:ℕ} (hn:0<n) (U:Set M):
 actual962Window h n U⊆U:=by
 intro q hq
 exact (actual962_mem_window h n U q).mp hq ⟨0,hn⟩

omit [TopologicalSpace M] in
theorem actual962_fixed_center (h:M→M) (n:ℕ) {U:Set M} {q:M} (hu:q∈U) (hq:h q=q):
 q∈actual962Window h n U:=by
 apply (actual962_mem_window h n U q).mpr
 intro j
 have e:h^[j.val] q=q:=Function.IsFixedPt.iterate hq j.val
 rwa [e]

omit [TopologicalSpace M] in
theorem actual962_window_invariant (h:M→M) (n:ℕ) (hn:0<n) (hp:∀q,h^[n] q=q)
 (U:Set M) (k:ℕ) {q:M} (hq:q∈actual962Window h n U):
 h^[k] q∈actual962Window h n U:=by
 apply (actual962_mem_window h n U _).mpr
 intro j
 rw [←Function.iterate_add_apply,←actual962_mod_iterate h n hp]
 exact (actual962_mem_window h n U q).mp hq ⟨_,Nat.mod_lt _ hn⟩

/-- Open quotient with exactly the finite orbits is open, from actual saturation. -/
theorem actual962_projection_open (π:M→N) (h:M→M) (n:ℕ) (hc:Continuous h)
 (hπ:IsQuotientMap π) (hf:∀v w:M,π v=π w ↔ ∃j:Fin n,v=h^[j.val] w):
 IsOpenMap π:=by
 intro U hu
 apply hπ.isOpen_preimage.mp
 have eq:π⁻¹'(π '' U)=⋃j:Fin n,(h^[j.val])⁻¹' U:=by
   ext q
   constructor
   · rintro ⟨a,ha,e⟩
     obtain ⟨j,rfl⟩:=(hf a q).mp e
     exact mem_iUnion.mpr ⟨j,ha⟩
   · intro hq
     obtain ⟨j,hj⟩:=mem_iUnion.mp hq
     exact ⟨h^[j.val] q,hj,(hf _ _).mpr ⟨j,rfl⟩⟩
 rw [eq]
 exact isOpen_iUnion (fun j=>hu.preimage (hc.iterate j.val))
#print axioms actual962_projection_open
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing809
