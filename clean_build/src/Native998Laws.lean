import Native998Operations
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07Reentry998
universe u v w
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {ι:Type v} {M:Type w} {domain:ι→Set E} {projection:ι→E→M}
namespace Native950Arrow

theorem identity_domain (op:∀i,IsOpen (domain i)) (i:ι) :
 (identity (projection:=projection) op i).map.source=domain i:=rfl

theorem identity_apply (op:∀i,IsOpen (domain i)) (i:ι) (x:E) :
 (identity (projection:=projection) op i).map x=x:=rfl

theorem inverse_mem (a:Native950Arrow domain projection) (x:E) (hx:x∈a.map.source) :
 a.map x∈a.inverse.map.source:=a.map.map_source hx

theorem inverse_apply (a:Native950Arrow domain projection) (x:E) (hx:x∈a.map.source) :
 a.inverse.map (a.map x)=x:=a.map.left_inv hx

theorem compose_mem (a b:Native950Arrow domain projection) (h:a.targetChart=b.sourceChart)
 (x:E) (hx:x∈a.map.source) (hy:a.map x∈b.map.source) :
 x∈(a.compose b h).map.source:=⟨hx,hy⟩

theorem compose_apply (a b:Native950Arrow domain projection) (h:a.targetChart=b.sourceChart)
 (x:E) : (a.compose b h).map x=b.map (a.map x):=rfl

theorem derivative_orientation (a:Native950Arrow domain projection) (x:E) (hx:x∈a.map.source) :
 0<LinearMap.det (a.derivative x).toLinearEquiv.toLinearMap :=by
 have h:=a.derivative_eq x hx
 rw [fderivWithin_of_isOpen a.map.open_source hx] at h
 change 0<(a.derivative x).toContinuousLinearMap.det
 rw [h]
 exact a.orientation x hx

def restrict (a:Native950Arrow domain projection) (U:Set E) : Native950Arrow domain projection where
 sourceChart:=a.sourceChart
 targetChart:=a.targetChart
 map:=a.map.restr U
 source_subset:=fun _ hx=>a.source_subset hx.1
 target_subset:=fun _ hy=>a.target_subset hy.1
 smooth:=a.smooth.mono (fun _ hx=>hx.1)
 smooth_inverse:=a.smooth_inverse.mono (fun _ hy=>hy.1)
 projection_eq:=fun x hx=>a.projection_eq x hx.1
 orientation:=fun x hx=>a.orientation x hx.1

theorem restrict_domain (a:Native950Arrow domain projection) (U:Set E)
 (oU:IsOpen U) (sub:U⊆a.map.source) : (a.restrict U).map.source=U :=by
 change a.map.source∩interior U=U
 rw [oU.interior_eq]
 exact inter_eq_right.mpr sub

theorem restrict_apply (a:Native950Arrow domain projection) (U:Set E) (x:E) :
 (a.restrict U).map x=a.map x:=rfl
end Native950Arrow
#print axioms Native950Arrow.derivative_orientation
#print axioms Native950Arrow.restrict
#print axioms Native950Arrow.restrict_domain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07Reentry998
