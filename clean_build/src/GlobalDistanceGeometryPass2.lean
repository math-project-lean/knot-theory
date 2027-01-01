import CompletedGlobalExtendedDistancePass2
import CanonicalIntrinsicDistanceGermPass2
open Set Filter Topology UniformSpace Function
open scoped ENNReal Topology Uniformity
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u
variable {X:Type u} [PseudoEMetricSpace X]
local notation "D" => completedIntrinsicExtendedDistance
theorem completedIntrinsicExtendedDistance_self (p:Completion X):D p p=0:=by
  refine Completion.induction_on (p:=fun x:Completion X=>D x x=0) p ?_ ?_
  · exact isClosed_eq (completedIntrinsicExtendedDistance_continuous.comp (continuous_id.prodMk continuous_id)) continuous_const
  · intro a; rw [completedIntrinsicExtendedDistance_coe,edist_self]

theorem completedIntrinsicExtendedDistance_symm (p q:Completion X):D p q=D q p:=by
  refine Completion.induction_on₂ (p:=fun x y:Completion X=>D x y=D y x) p q ?_ ?_
  · exact isClosed_eq completedIntrinsicExtendedDistance_continuous (completedIntrinsicExtendedDistance_continuous.comp (continuous_snd.prodMk continuous_fst))
  · intro a b; rw [completedIntrinsicExtendedDistance_coe,completedIntrinsicExtendedDistance_coe,edist_comm]

theorem completedIntrinsicExtendedDistance_triangle (p q r:Completion X):D p r≤D p q+D q r:=by
  refine Completion.induction_on₃ (p:=fun x y z:Completion X=>D x z≤D x y+D y z) p q r ?_ ?_
  · exact isClosed_le (completedIntrinsicExtendedDistance_continuous.comp (continuous_fst.prodMk continuous_snd.snd))
        ((completedIntrinsicExtendedDistance_continuous.comp (continuous_fst.prodMk continuous_snd.fst)).add (completedIntrinsicExtendedDistance_continuous.comp continuous_snd))
  · intro a b c; rw [completedIntrinsicExtendedDistance_coe,completedIntrinsicExtendedDistance_coe,completedIntrinsicExtendedDistance_coe];exact edist_triangle _ _ _

theorem completedIntrinsicExtendedDistance_definite {Y:Type u} (A:EMetricSpace Y):
    letI:=A; ∀ p q:Completion Y, D p q=0 ↔ p=q:=by
  letI:=A
  intro p q
  refine ⟨?_,fun h=>h ▸ completedIntrinsicExtendedDistance_self q⟩
  intro h
  let f:=fun ab:Y×Y=>((ab.1:Completion Y),(ab.2:Completion Y))
  let F:=comap f (𝓝 (p,q))
  letI:F.NeBot:=pairCompletedRegularGermNeBot A p q
  have read:Tendsto (fun ab:Y×Y=>edist ab.1 ab.2) F (𝓝 (0:ENNReal)):=h ▸ globalCompletedDistanceReadback A p q
  have small:Tendsto id F (𝓤 Y):=by
    apply uniformity_basis_edist.tendsto_right_iff.mpr
    intro ε hε
    exact read (Iio_mem_nhds hε)
  have uc:Tendsto f (𝓤 Y) (𝓤 (Completion Y)):=Completion.uniformContinuous_coe Y
  have up:Tendsto f F (𝓤 (Completion Y)):=uc.comp small
  have near:Tendsto f F (𝓝 (p,q)):=tendsto_comap
  apply eq_of_clusterPt_uniformity
  exact Filter.neBot_of_le (le_inf near up:map f F ≤ 𝓝 (p,q) ⊓ 𝓤 (Completion Y))

#print axioms completedIntrinsicExtendedDistance_definite
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
