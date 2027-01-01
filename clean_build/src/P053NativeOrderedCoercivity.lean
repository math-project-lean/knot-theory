import GeometryCovariantControl

/-! Positivity and parameter continuity of the unchanged all-slot native
metric contraction. No slot, degree, or factorial is removed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Set Function
open scoped Topology ContDiff BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets

namespace P053.NativeOrderedCoercivity
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (g : NativeMetricData A) (i : A.Chart) {q : ℕ}

 theorem nonneg (z : A.Model) (hz : z ∈ A.domain i) (T : NativeOrdered A.dimension q (V i)) :
    0 ≤ nativeOrderedPairing g i z T T := by
  rw [← nativeOrderedEnergy_eq_intrinsic g i z hz T]
  exact orderedCoefficientEnergy_nonneg _ _

 theorem eq_zero_iff (z : A.Model) (hz : z ∈ A.domain i) (T : NativeOrdered A.dimension q (V i)) :
    nativeOrderedPairing g i z T T = 0 ↔ T = 0 := by
  constructor
  · intro h
    let F := Geometry.GG37.nativeMetricFrameCLE A g i z hz
    let b := (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis.map F.toLinearEquiv
    have hb (k : Fin A.dimension) : b k = Geometry.GG37.nativeMetricFrame A g i z k := by
      rw [Module.Basis.map_apply]
      exact Geometry.GG37.nativeMetricFrameCLE_apply_basis A g i z hz k
    have he : orderedCoefficientEnergy (fun k => b k) T = 0 := by
      have hf : (fun k => b k) = Geometry.GG37.nativeMetricFrame A g i z := funext hb
      rw [hf,nativeOrderedEnergy_eq_intrinsic g i z hz T,h]
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ : Fin q => b)
    intro a
    have ht : ‖T (fun j => b (a j))‖^2 ≤ orderedCoefficientEnergy (fun k => b k) T :=
      Finset.single_le_sum (fun k _ => sq_nonneg ‖T (fun j => b (k j))‖) (Finset.mem_univ a)
    rw [he] at ht
    have hn : ‖T (fun j => b (a j))‖ = 0 := by nlinarith [norm_nonneg (T (fun j => b (a j)))]
    exact norm_eq_zero.mp hn
  · rintro rfl
    rw [← nativeOrderedEnergy_eq_intrinsic g i z hz (0 : NativeOrdered A.dimension q (V i))]
    exact orderedCoefficientEnergy_zero _

 theorem pos (z : A.Model) (hz : z ∈ A.domain i) (T : NativeOrdered A.dimension q (V i))
    (hT : T ≠ 0) : 0 < nativeOrderedPairing g i z T T :=
  lt_of_le_of_ne (nonneg g i z hz T) (Ne.symm (mt (eq_zero_iff g i z hz T).mp hT))

 theorem scale (z : A.Model) (hz : z ∈ A.domain i) (r : ℝ)
    (T : NativeOrdered A.dimension q (V i)) :
    nativeOrderedPairing g i z (r • T) (r • T) = r^2 * nativeOrderedPairing g i z T T := by
  rw [nativeOrderedPairing_smul_left,nativeOrderedPairing_comm g i z hz T (r • T),nativeOrderedPairing_smul_left]
  ring

 theorem continuousOn_pairing {X : Type*} [TopologicalSpace X] (K : Set X)
    (p : X → A.Model) (hp : ContinuousOn p K) (hpi : MapsTo p K (A.domain i))
    (T U : X → NativeOrdered A.dimension q (V i)) (hT : ContinuousOn T K) (hU : ContinuousOn U K) :
    ContinuousOn (fun x => nativeOrderedPairing g i (p x) (T x) (U x)) K := by
  classical
  unfold nativeOrderedPairing
  apply continuousOn_finset_sum
  intro b _
  apply continuousOn_finset_sum
  intro c _
  apply ContinuousOn.mul
  · apply continuousOn_finset_prod
    intro j _
    exact (Geometry.GG37.nativeInverseGramEntry_smooth A g i (b j) (c j)).continuousOn.comp hp hpi
  · exact ContinuousOn.inner
      ((orderedEvaluation (V := V i) (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (b j))).continuous.comp_continuousOn hT)
      ((orderedEvaluation (V := V i) (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (c j))).continuous.comp_continuousOn hU)

#print axioms eq_zero_iff
#print axioms pos
#print axioms scale
#print axioms continuousOn_pairing
end P053.NativeOrderedCoercivity
end
