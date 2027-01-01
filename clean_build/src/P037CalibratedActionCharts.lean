import P037GlobalSignedCore
import P037CalibratedChartTransport

/-! Calibrated orientation is independent of the genuine source and target
charts. A proved local action can therefore be transported to every actual
pair of overlapping charts, retaining all true Jacobians. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Calibration
open P037NativeAtlas P037OriginalFlat

section Euclidean
variable {m : ℕ}
  (f g : PartialDiffeomorph 𝓘(ℝ,NativeE m) 𝓘(ℝ,NativeE m) (NativeE m) (NativeE m) ∞)

theorem trans_derivative (z : NativeE m) (hz : z ∈ (f.trans g).source) :
    fderiv ℝ (f.trans g) z = (fderiv ℝ g (f z)).comp (fderiv ℝ f z) := by
  exact fderiv_comp z
    ((g.contMDiffOn_toFun.contDiffOn.contDiffAt (g.open_source.mem_nhds hz.2)).differentiableAt (by simp))
    ((f.contMDiffOn_toFun.contDiffOn.contDiffAt (f.open_source.mem_nhds hz.1)).differentiableAt (by simp))

theorem calibrated_trans (ε δ η : NativeE m → ℝ) (z : NativeE m)
    (hz : z ∈ (f.trans g).source) (hs : (δ (f z))^2=1)
    (hf : 0 < δ (f z) * (fderiv ℝ f z).det * ε z)
    (hg : 0 < η (g (f z)) * (fderiv ℝ g (f z)).det * δ (f z)) :
    0 < η ((f.trans g) z) * (fderiv ℝ (f.trans g) z).det * ε z := by
  rw [trans_derivative f g z hz]
  change 0 < η (g (f z)) *
    ((fderiv ℝ g (f z)).toLinearMap.comp (fderiv ℝ f z).toLinearMap).det * ε z
  rw [LinearMap.det_comp]
  have h := mul_pos hg hf
  have he : (η (g (f z)) * (fderiv ℝ g (f z)).det * δ (f z)) *
      (δ (f z) * (fderiv ℝ f z).det * ε z) =
      (η (g (f z)) * ((fderiv ℝ g (f z)).det * (fderiv ℝ f z).det) * ε z) *
        (δ (f z))^2 := by ring
  rw [he,hs,mul_one] at h
  exact h
end Euclidean

section Charts
universe u
variable {M ι : Type u} [TopologicalSpace M]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [ChartedSpace H M] (I : ModelWithCorners ℝ E H) {m : ℕ}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (ε : ι → NativeE m → ℝ)
  (hs : ∀ i z, z ∈ (C i).target → (ε i z)^2=1)
  (calibrated : ∀ i j z, z ∈ (overlap I C i j).source →
    0 < ε j (overlap I C i j z) * (fderiv ℝ (overlap I C i j) z).det * ε i z)
  (f : Diffeomorph I I M M ∞)

def chartAction (i j : ι) := ((C i).symm.trans f.toPartialDiffeomorph).trans (C j)

include hs calibrated in
theorem action_positive_of_one_pair (i j a b : ι) (z : NativeE m)
    (hz : z ∈ (chartAction I C f i j).source)
    (ha : (C i).symm z ∈ (C a).source)
    (hb : f ((C i).symm z) ∈ (C b).source)
    (hp : 0 < ε b (C b (f ((C i).symm z))) *
      (fderiv ℝ (chartAction I C f a b) (C a ((C i).symm z))).det *
      ε a (C a ((C i).symm z))) :
    0 < ε j (chartAction I C f i j z) *
      (fderiv ℝ (chartAction I C f i j) z).det * ε i z := by
  let A := overlap I C i a
  let T := chartAction I C f a b
  let B := overlap I C b j
  let Q := A.trans (T.trans B)
  have hA : z ∈ A.source := ⟨hz.1.1,ha⟩
  have hAv : A z=C a ((C i).symm z) := rfl
  have hAi : (C a).symm (A z)=(C i).symm z := (C a).left_inv ha
  have hT : A z ∈ T.source := by
    refine ⟨⟨(C a).map_source ha,mem_univ _⟩,?_⟩
    change f ((C a).symm (A z)) ∈ (C b).source
    rw [hAi]
    exact hb
  have hTv : T (A z)=C b (f ((C i).symm z)) := by
    change C b (f ((C a).symm (A z)))=_
    rw [hAi]
  have hB : T (A z) ∈ B.source := by
    refine ⟨?_,?_⟩
    · rw [hTv];exact (C b).map_source hb
    · change (C b).symm (T (A z)) ∈ (C j).source
      rw [hTv]
      exact (congrArg (fun p : M => p ∈ (C j).source) ((C b).left_inv hb)).mpr hz.2
  have hQ : z ∈ Q.source := ⟨hA,⟨hT,hB⟩⟩
  have hv : ∀ v ∈ Q.source, Q v=chartAction I C f i j v := by
    intro v h
    have hva : (C i).symm v ∈ (C a).source := h.1.2
    have hvb : f ((C a).symm (C a ((C i).symm v))) ∈ (C b).source := h.2.1.2
    have hvb' : f ((C i).symm v) ∈ (C b).source :=
      (congrArg (fun p : M => f p ∈ (C b).source) ((C a).left_inv hva)).mp hvb
    change C j ((C b).symm (C b (f ((C a).symm (C a ((C i).symm v)))))) =
      C j (f ((C i).symm v))
    exact (congrArg (fun p : M => C j ((C b).symm (C b (f p)))) ((C a).left_inv hva)).trans
      (congrArg (C j) ((C b).left_inv hvb'))
  have hd : fderiv ℝ Q z=fderiv ℝ (chartAction I C f i j) z :=
    (Filter.eventuallyEq_of_mem (Q.open_source.mem_nhds hQ) hv).fderiv_eq
  have hpT : 0 < ε b (T (A z)) * (fderiv ℝ T (A z)).det * ε a (A z) := by
    rw [hTv]
    exact hp
  have hpB := calibrated b j (T (A z)) hB
  have hpTB := calibrated_trans T B (ε a) (ε b) (ε j) (A z) ⟨hT,hB⟩
    (hs b _ hB.1) hpT hpB
  have hpA := calibrated i a z hA
  have hpQ := calibrated_trans A (T.trans B) (ε i) (ε a) (ε j) z hQ
    (hs a _ ((C a).map_source ha)) hpA hpTB
  rw [hv z hQ,hd] at hpQ
  exact hpQ
end Charts

#print axioms calibrated_trans
#print axioms action_positive_of_one_pair
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037Calibration
