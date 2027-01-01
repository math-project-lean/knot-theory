import KnotHolonomy.Family.KnotTubeMap

/-!
The qualified normed inverse theorem through actual full-target manifold
charts. Smoothness is required and retained on one actual open neighborhood;
pointwise C-infinity is not silently strengthened to that neighborhood.
This local helper is used by the generated boundary sphere map below.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceSmoothFullChartInverse
open KnotHolonomy.Unknotting.DiagramEquivalence (exists_smooth_inverse_chart)

theorem localDiffeomorphAt_of_full_charts
    {A B M N : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace M] [ChartedSpace A M]
    [TopologicalSpace N] [ChartedSpace B N]
    (f : M → N) (U : Set M) (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f U) (p : M) (hp : p∈U)
    (hbij : Bijective (mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) f p))
    (c : OpenPartialHomeomorph M A) (d : OpenPartialHomeomorph N B)
    (hcT : c.target=univ) (hdT : d.target=univ) (hcp : p∈c.source) (hdp : f p∈d.source)
    (hc : ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ c c.source)
    (hci : ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ c.symm c.target)
    (hd : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ d d.source)
    (hdi : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ d.symm d.target) :
    IsLocalDiffeomorphAt 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f p := by
  let a : A := c p
  let g : A → B := d ∘ f ∘ c.symm
  have hcig : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ c.symm := by
    rw [←contMDiffOn_univ,←hcT]
    exact hci
  let V0 : Set A := c.symm ⁻¹' U
  have hV0 : IsOpen V0 := hU.preimage hcig.continuous
  have hinside : ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ (f ∘ c.symm) V0 :=
    hf.comp hcig.contMDiffOn (fun _ h=>h)
  let V : Set A := V0 ∩ (f ∘ c.symm) ⁻¹' d.source
  have hV : IsOpen V := hinside.continuousOn.isOpen_inter_preimage hV0 d.open_source
  have haV : a∈V := by
    constructor
    · change c.symm (c p)∈U
      rwa [c.left_inv hcp]
    · change f (c.symm (c p))∈d.source
      rwa [c.left_inv hcp]
  have hg : ContDiffOn ℝ ∞ g V :=
    (hd.comp (hinside.mono (fun _ h=>h.1)) (fun _ h=>h.2)).contDiffOn
  have hcD : c.MDifferentiable 𝓘(ℝ,A) 𝓘(ℝ,A) :=
    ⟨hc.mdifferentiableOn (by simp),hci.mdifferentiableOn (by simp)⟩
  have hdD : d.MDifferentiable 𝓘(ℝ,B) 𝓘(ℝ,B) :=
    ⟨hd.mdifferentiableOn (by simp),hdi.mdifferentiableOn (by simp)⟩
  have hca : a∈c.target := c.map_source hcp
  have hda : f (c.symm a)∈d.source := haV.2
  have hcf := hcD.mdifferentiableAt_symm hca
  have hff : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,B) f (c.symm a) :=
    (hf.contMDiffAt (hU.mem_nhds haV.1)).mdifferentiableAt (by simp)
  have hdf := hdD.mdifferentiableAt hda
  have hgb : Bijective (mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) g a) := by
    change Bijective (mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) (d ∘ (f ∘ c.symm)) a)
    rw [mfderiv_comp a hdf (hff.comp a hcf),mfderiv_comp a hff hcf]
    have hfb : Bijective (mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) f (c.symm a)) := by
      rw [show c.symm a=p from c.left_inv hcp]
      exact hbij
    exact (hdD.mfderiv_bijective hda).comp (hfb.comp (hcD.symm.mfderiv_bijective hca))
  have hgf : Bijective (fderiv ℝ g a) := by
    rw [mfderiv_eq_fderiv] at hgb
    convert hgb using 1 <;> rfl
  let L : A ≃L[ℝ] B :=
    (LinearEquiv.ofBijective (fderiv ℝ g a).toLinearMap hgf).toContinuousLinearEquiv
  obtain ⟨G,hG,-,hGg⟩ := hg.exists_contDiff_eventuallyEq_of_finiteDimensional (hV.mem_nhds haV)
  have hGD : HasFDerivAt G (L : A →L[ℝ] B) a := by
    have h := (hG.differentiable (by simp) a).hasFDerivAt
    rw [hGg.fderiv_eq] at h
    exact h
  obtain ⟨e,he,hea,hes,het⟩ := exists_smooth_inverse_chart hG L hGD
  obtain ⟨W,hWsub,hWopen,haW⟩ := mem_nhds_iff.mp (inter_mem hGg (hV.mem_nhds haV))
  let er := e.restrOpen W hWopen
  let pc : PartialDiffeomorph 𝓘(ℝ,A) 𝓘(ℝ,A) M A ∞ := {
    toPartialEquiv := c.toPartialEquiv
    open_source := c.open_source
    open_target := c.open_target
    contMDiffOn_toFun := hc
    contMDiffOn_invFun := hci }
  let pe : PartialDiffeomorph 𝓘(ℝ,A) 𝓘(ℝ,B) A B ∞ := {
    toPartialEquiv := er.toPartialEquiv
    open_source := er.open_source
    open_target := er.open_target
    contMDiffOn_toFun := (hes.mono (fun _ h=>h.1)).contMDiffOn
    contMDiffOn_invFun := (het.mono (fun _ h=>h.1)).contMDiffOn }
  let pd : PartialDiffeomorph 𝓘(ℝ,B) 𝓘(ℝ,B) N B ∞ := {
    toPartialEquiv := d.toPartialEquiv
    open_source := d.open_source
    open_target := d.open_target
    contMDiffOn_toFun := hd
    contMDiffOn_invFun := hdi }
  refine ⟨pc.trans (pe.trans pd.symm),?_,?_⟩
  · change p∈c.source ∧ c p∈er.source ∧ er (c p)∈d.target
    exact ⟨hcp,⟨hea,haW⟩,by rw [hdT];trivial⟩
  · intro q hq
    change q∈c.source ∧ c q∈er.source ∧ er (c q)∈d.target at hq
    have hWq := hWsub hq.2.1.2
    have hfq : f q∈d.source := by
      have h : f (c.symm (c q))∈d.source := hWq.2.2
      rwa [c.left_inv hq.1] at h
    change f q=d.symm (er (c q))
    rw [show er (c q)=G (c q) from he _,hWq.1]
    change f q=d.symm (d (f (c.symm (c q))))
    rw [c.left_inv hq.1,d.left_inv hfq]

#print axioms localDiffeomorphAt_of_full_charts
end KnotHolonomy.ContractRevision20261109.SourceSmoothFullChartInverse
