import Intrinsic805PseudoEMetric
noncomputable section
set_option autoImplicit false
open Set Filter Function Topology
open scoped ENNReal Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02

theorem relative820_one_closure_bound {X:Type*}
    (D T:X→X→ℝ≥0∞) (p q:X) (u v:ℕ→X)
    (triD:∀x y z,D x z≤D x y+D y z)
    (triT:∀x y z,T x z≤T x y+T y z)
    (du:Tendsto (fun i=>D p (u i)) atTop (𝓝 0))
    (dv:Tendsto (fun i=>D (v i) q) atTop (𝓝 0))
    (tu:Tendsto (fun i=>T (u i) p) atTop (𝓝 0))
    (tv:Tendsto (fun i=>T q (v i)) atTop (𝓝 0))
    (eq:∀i,D (u i) (v i)=T (u i) (v i)):
    D p q≤T p q:=by
  have t0:Tendsto (fun i=>D p (u i)+((T (u i) p+T p q)+T q (v i))+D (v i) q) atTop (𝓝 (T p q)):=by
    have h:= (du.add ((tu.add (tendsto_const_nhds (x:=T p q))).add tv)).add dv
    simpa using h
  apply ge_of_tendsto t0
  exact Eventually.of_forall (fun i=>calc
    D p q ≤ D p (v i)+D (v i) q:=triD _ _ _
    _ ≤ (D p (u i)+D (u i) (v i))+D (v i) q:=add_le_add (triD p (u i) (v i)) le_rfl
    _ = (D p (u i)+T (u i) (v i))+D (v i) q:=by rw [eq i]
    _ ≤ (D p (u i)+((T (u i) p+T p q)+T q (v i)))+D (v i) q:=
      add_le_add (add_le_add le_rfl ((triT (u i) q (v i)).trans (add_le_add (triT (u i) p q) le_rfl))) le_rfl)

theorem relative820_all_endpoints {X R:Type*}
    (f:R→X) (D T:X→X→ℝ≥0∞)
    (sd:∀x y,D x y=D y x) (st:∀x y,T x y=T y x)
    (td:∀x y z,D x z≤D x y+D y z) (tt:∀x y z,T x z≤T x y+T y z)
    (rep:∀x,∃u:ℕ→R,Tendsto (fun i=>D x (f (u i))) atTop (𝓝 0) ∧
                        Tendsto (fun i=>T x (f (u i))) atTop (𝓝 0))
    (eq:∀u v,D (f u) (f v)=T (f u) (f v)):
    ∀x y,D x y=T x y:=by
  intro x y
  obtain ⟨u,du,tu⟩:=rep x
  obtain ⟨v,dv,tv⟩:=rep y
  have urD:Tendsto (fun i=>D (f (u i)) x) atTop (𝓝 0):=by simpa only [sd x] using du
  have urT:Tendsto (fun i=>T (f (u i)) x) atTop (𝓝 0):=by simpa only [st x] using tu
  have vrD:Tendsto (fun i=>D (f (v i)) y) atTop (𝓝 0):=by simpa only [sd y] using dv
  have vrT:Tendsto (fun i=>T (f (v i)) y) atTop (𝓝 0):=by simpa only [st y] using tv
  exact le_antisymm
    (relative820_one_closure_bound D T x y _ _ td tt du vrD urT tv (fun i=>eq _ _))
    (relative820_one_closure_bound T D x y _ _ tt td tu vrT urD dv (fun i=>(eq _ _).symm))
#print axioms relative820_all_endpoints
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
