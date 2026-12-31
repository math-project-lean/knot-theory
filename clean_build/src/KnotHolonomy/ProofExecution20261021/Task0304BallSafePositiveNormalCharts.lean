import KnotHolonomy.ProofExecution20261021.Task0304BallSafePositiveAtlas
import KnotHolonomy.ProofExecution20261021.Task0304ActualOrientedNormalChart
import Mathlib.Topology.Maps.Basic

/-!
Local positive ambient normal charts for the SAME ball-safe packet. One actual
positive surface atlas, its manifold structure and immersion are retained.
The explicit continuous linear equivalence e determines the ambient coordinates
used in the determinant; it is not asserted to agree with a canonical ambient
orientation. At each point one actual chart in the SAME positive cover C
is selected and recentered; its normal coordinates are corrected by the oriented-normal parent, and its ambient source
is restricted using the actual embedding topology. Thus the zero normal-coordinate
locus equals the entire original K within that source. The actual derivative of
the literal inverse has positive determinant on the entire returned target.
Only centre-specific normal directions are chosen. No continuous choice of
normal directions, global normal frame, tube, meridian, Circle map or W is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function Filter
open scoped Manifold ContDiff Topology InnerProductSpace

namespace KnotHolonomy.ProofExecution20261021.Task0304BallSafePositiveNormalCharts

open KnotHolonomy.Geometry
open SurfaceLocalGeometry
open KnotHolonomy.Unknotting
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open Task0304BallSafeDependentPacket
open Task0304BallSafePositiveAtlas
open Task0304ActualOrientedNormalChart

/-- Smooth immersion in every chart of the SAME maximal atlas. This does not
assert that the arbitrary distinguished chartAt belongs to the positive cover. -/
private theorem maximal_chart_actual_immersion
    {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold (𝓡 2) ∞ M]
    (i : M → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ p : M, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p))
    (d : OpenPartialHomeomorph M Plane)
    (hd : d ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) :
    ∀ y ∈ d.target,
      ContDiffAt ℝ ∞ (fun z : Plane => i (d.symm z)) y ∧
        Injective (fderiv ℝ (fun z : Plane => i (d.symm z)) y) := by
  intro y hy
  have hs : ContMDiffAt (𝓡 2) (𝓡 2) ∞ d.symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas hd hy
  have hsi : ContMDiffAt (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ (i ∘ d.symm) y :=
    hiSmooth.contMDiffAt.comp y hs
  refine ⟨by simpa only [Function.comp_def] using hsi.contDiffAt, ?_⟩
  have he : d.MDifferentiable (𝓡 2) (𝓡 2) := by
    constructor
    · intro x hx
      exact ((contMDiffAt_of_mem_maximalAtlas hd hx).mdifferentiableAt
        (by simp)).mdifferentiableWithinAt
    · intro x hx
      exact ((contMDiffAt_symm_of_mem_maximalAtlas hd hx).mdifferentiableAt
        (by simp)).mdifferentiableWithinAt
  have hdi : MDifferentiableAt (𝓡 2) 𝓘(ℝ,SphereChart.E4) i (d.symm y) :=
    hiSmooth.contMDiffAt.mdifferentiableAt (by simp)
  have hdd : MDifferentiableAt (𝓡 2) (𝓡 2) d.symm y :=
    he.mdifferentiableAt_symm hy
  have hMF : Injective
      (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) (i ∘ d.symm) y) := by
    rw [mfderiv_comp y hdi hdd]
    exact (hiImm (d.symm y)).comp (he.symm.mfderiv_injective hy)
  rw [mfderiv_eq_fderiv] at hMF
  intro a b hab
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.injective
  apply hMF
  simpa only [ContinuousLinearMap.comp_apply, Function.comp_def,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using
      congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((i ∘ d.symm) y)).symm hab

private theorem embedded_local_positive_normal_chart
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    {M : Type u} [TopologicalSpace M]
    (i : M → SphereChart.E4) (hi : _root_.Topology.IsEmbedding i)
    (d : OpenPartialHomeomorph M Plane) (p : M) (hp : p ∈ d.source)
    (hd : ∀ x ∈ d.target,
      ContDiffAt ℝ ∞ (fun z : Plane => i (d.symm z)) x ∧
        Injective (fderiv ℝ (fun z : Plane => i (d.symm z)) x)) :
    let f : Plane → SphereChart.E4 := fun z => i (d.symm (z+d p))
    let L : Plane →L[ℝ] SphereChart.E4 := fderiv ℝ f 0
    HasFDerivAt f L 0 ∧ Injective L ∧
    ∃ N : Plane →L[ℝ] SphereChart.E4,
      Injective N ∧ (∀ v t, inner ℝ (L v) (N t) = 0) ∧
      HasFDerivAt (fun z : Plane × Plane => f z.1 + N z.2)
        (L.comp (ContinuousLinearMap.fst ℝ Plane Plane) +
          N.comp (ContinuousLinearMap.snd ℝ Plane Plane)) (0,0) ∧
      0 < LinearMap.det
        (e.symm.toContinuousLinearMap.comp
          (L.comp (ContinuousLinearMap.fst ℝ Plane Plane) +
            N.comp (ContinuousLinearMap.snd ℝ Plane Plane))).toLinearMap ∧
      ∃ E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane),
        i p ∈ E.source ∧ E (i p) = (0,0) ∧
        (∀ z, E.symm z = i (d.symm (z.1+d p)) + N z.2) ∧
        (∀ z ∈ E.target, z.1+d p ∈ d.target) ∧
        ContDiffOn ℝ ∞ E E.source ∧
        ContDiffOn ℝ ∞ E.symm E.target ∧
        (∀ z ∈ E.target,
          0 < LinearMap.det
            (e.symm.toContinuousLinearMap.comp
              (fderiv ℝ (fun w : Plane × Plane =>
                i (d.symm (w.1+d p)) + N w.2) z)).toLinearMap) ∧
        _root_.Topology.IsOpenEmbedding
          (fun z : ↥E.target => i (d.symm (z.val.1+d p)) + N z.val.2) ∧
        (∀ y ∈ E.source, y ∈ range i ↔ (E y).2 = 0) := by
  classical
  let g : Plane → SphereChart.E4 := fun z => i (d.symm z)
  let f : Plane → SphereChart.E4 := fun z => g (z+d p)
  let L : Plane →L[ℝ] SphereChart.E4 := fderiv ℝ f 0
  let U : Set Plane := {z | z+d p ∈ d.target}
  have hU : IsOpen U := d.open_target.preimage (continuous_id.add continuous_const)
  have h0 : (0 : Plane) ∈ U := by
    simpa only [U, mem_ofPred_eq, zero_add] using d.map_source hp
  have hf : ContDiffOn ℝ ∞ f U := by
    intro z hz
    exact ((hd (z+d p) hz).1.comp z (contDiffAt_id.add contDiffAt_const)).contDiffWithinAt
  have hgd : HasFDerivAt g (fderiv ℝ g (d p)) (d p) :=
    ((hd (d p) (d.map_source hp)).1.differentiableAt (by simp)).hasFDerivAt
  have hgd' : HasFDerivAt g (fderiv ℝ g (d p)) (id (0 : Plane) + d p) := by
    simpa only [id_eq, zero_add] using hgd
  have hfd : HasFDerivAt f (fderiv ℝ g (d p)) 0 := by
    simpa only [f, Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
      hgd'.comp (0 : Plane) ((hasFDerivAt_id (0 : Plane)).add_const (d p))
  have hL : L = fderiv ℝ g (d p) := hfd.fderiv
  have hder : HasFDerivAt f L 0 := by
    rw [hL]
    exact hfd
  have hinj : Injective L := by
    rw [hL]
    exact (hd (d p) (d.map_source hp)).2
  have hf0 : f 0 = i p := by
    simp only [f, g, zero_add, d.left_inv hp]
  obtain ⟨N,hNinj,hNorth,hPhiDer,hBlockPositive,E0,hE0p,hE0center,
    hE0formula,hE0U,hE0smooth,hE0inv,hE0positive,_hE0open,hE0zero⟩ :=
      actual_oriented_normal_chart e f U hU h0 hf L hder hinj
  let V0 : Set Plane := {z | (z,0) ∈ E0.target}
  have hV0open : IsOpen V0 :=
    E0.open_target.preimage (continuous_id.prodMk continuous_const)
  have hV00 : (0 : Plane) ∈ V0 := by
    change ((0,0) : Plane × Plane) ∈ E0.target
    rw [← hE0center]
    exact E0.map_source hE0p
  let T : Set Plane := {z | z-d p ∈ V0} ∩ d.target
  have hTopen : IsOpen T :=
    (hV0open.preimage (continuous_id.sub continuous_const)).inter d.open_target
  let O : Set M := d.symm '' T
  have hOopen : IsOpen O :=
    d.isOpen_image_symm_of_subset_target hTopen inter_subset_right
  have hpO : p ∈ O := by
    refine ⟨d p,?_,d.left_inv hp⟩
    exact ⟨by change d p - d p ∈ V0; simpa only [sub_self] using hV00,d.map_source hp⟩
  obtain ⟨V,hVopen,hVO⟩ := hi.isInducing.isOpen_iff.mp hOopen
  have hipV : i p ∈ V := by
    change p ∈ i ⁻¹' V
    rw [hVO]
    exact hpO
  have hOpatch (x : M) (hx : i x ∈ V) : i x ∈ f '' V0 := by
    have hxO : x ∈ O := by
      rw [← hVO]
      exact hx
    obtain ⟨z,hz,hzx⟩ := hxO
    refine ⟨z-d p,hz.1,?_⟩
    change i (d.symm ((z-d p)+d p)) = i x
    rw [sub_add_cancel,hzx]
  let E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane) :=
    E0.restrOpen V hVopen
  have hEp : i p ∈ E.source := by
    exact ⟨by simpa only [hf0] using hE0p,hipV⟩
  have hEsource : E.source ⊆ E0.source := inter_subset_left
  have hEtarget : E.target ⊆ E0.target := inter_subset_left
  have hEformula (z : Plane × Plane) :
      E.symm z = i (d.symm (z.1+d p)) + N z.2 := hE0formula z
  refine ⟨hder,hinj,N,hNinj,hNorth,hPhiDer,hBlockPositive,E,hEp,?_,hEformula,
    ?_,?_,?_,?_,?_,?_⟩
  · change E0 (i p) = (0,0)
    simpa only [hf0] using hE0center
  · intro z hz
    exact hE0U (hEtarget hz)
  · exact hE0smooth.mono hEsource
  · exact hE0inv.mono hEtarget
  · intro z hz
    exact hE0positive z (hEtarget hz)
  · have hopen : _root_.Topology.IsOpenEmbedding
        (fun z : ↥E.target => E.symm z.val) := E.symm.isOpenEmbedding_restrict
    simpa only [hEformula] using hopen
  · intro y hy
    constructor
    · rintro ⟨x,hxy⟩
      have hxV : i x ∈ V := by
        rw [hxy]
        exact hy.2
      have hyPatch : y ∈ f '' V0 := by
        rw [← hxy]
        exact hOpatch x hxV
      exact (hE0zero y hy.1).mp hyPatch
    · intro hn
      obtain ⟨z,hz,hzy⟩ := (hE0zero y hy.1).mpr hn
      exact ⟨d.symm (z+d p),hzy⟩

/-- One SAME-P positive surface atlas, with literal positive ambient normal charts
at every point, using a chart in that SAME positive cover C, relative to the
explicit ambient coordinate identification e. Each local zero locus is the entire original K inside its admitted source. -/
theorem ball_safe_packet_actual_positive_normal_charts
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) :
    ∃ cSigma : ChartedSpace Plane P.Sigma,
      letI : ChartedSpace Plane P.Sigma := cSigma
      ∃ hM : IsManifold (𝓡 2) ∞ P.Sigma,
        letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
        ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ P.iSigma ∧
        (∀ p : P.Sigma, Injective
          (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) P.iSigma p)) ∧
        ∃ C : Set (OpenPartialHomeomorph P.Sigma Plane),
          (∀ p : P.Sigma, ∃ chi ∈ C, p ∈ chi.source) ∧
          C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ P.Sigma ∧
          (∀ chi ∈ C, ∀ psi ∈ C,
            ∀ y ∈ (chi.symm.trans psi).source,
              0 < LinearMap.det (fderiv ℝ (chi.symm.trans psi) y).toLinearMap) ∧
          (∀ p : P.Sigma,
            ∃ d ∈ C, p ∈ d.source ∧
            let f : Plane → SphereChart.E4 := fun z => P.iSigma (d.symm (z+d p))
            let L : Plane →L[ℝ] SphereChart.E4 := fderiv ℝ f 0
            HasFDerivAt f L 0 ∧ Injective L ∧
            ∃ N : Plane →L[ℝ] SphereChart.E4,
              Injective N ∧ (∀ v t, inner ℝ (L v) (N t) = 0) ∧
              HasFDerivAt (fun z : Plane × Plane => f z.1 + N z.2)
                (L.comp (ContinuousLinearMap.fst ℝ Plane Plane) +
                  N.comp (ContinuousLinearMap.snd ℝ Plane Plane)) (0,0) ∧
              0 < LinearMap.det
                (e.symm.toContinuousLinearMap.comp
                  (L.comp (ContinuousLinearMap.fst ℝ Plane Plane) +
                    N.comp (ContinuousLinearMap.snd ℝ Plane Plane))).toLinearMap ∧
              ∃ E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane),
                P.iSigma p ∈ E.source ∧ E (P.iSigma p) = (0,0) ∧
                (∀ z, E.symm z = P.iSigma (d.symm (z.1+d p)) + N z.2) ∧
                (∀ z ∈ E.target, z.1+d p ∈ d.target) ∧
                ContDiffOn ℝ ∞ E E.source ∧
                ContDiffOn ℝ ∞ E.symm E.target ∧
                (∀ z ∈ E.target,
                  0 < LinearMap.det
                    (e.symm.toContinuousLinearMap.comp
                      (fderiv ℝ (fun w : Plane × Plane =>
                        P.iSigma (d.symm (w.1+d p)) + N w.2) z)).toLinearMap) ∧
                _root_.Topology.IsOpenEmbedding
                  (fun z : ↥E.target => P.iSigma (d.symm (z.val.1+d p)) + N z.val.2) ∧
                (∀ y ∈ E.source, y ∈ P.K ↔ (E y).2 = 0)) := by
  classical
  obtain ⟨cSigma,hM,_hcharts,hiSmooth,hiImm,C,hCover,hMax,hPositive⟩ :=
    ball_safe_packet_actual_positive_atlas m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  have hi : _root_.Topology.IsEmbedding P.iSigma :=
    _root_.Topology.IsEmbedding.subtypeVal.comp
      (Homeomorph.ulift : P.Sigma ≃ₜ ↥P.K).isEmbedding
  have hRange : range P.iSigma = P.K := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact x.down.property
    · intro hy
      exact ⟨ULift.up (⟨y,hy⟩ : ↥P.K),rfl⟩
  refine ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,?_⟩
  intro p
  obtain ⟨d,hdC,hpd⟩ := hCover p
  refine ⟨d,hdC,hpd,?_⟩
  simpa only [hRange] using
    embedded_local_positive_normal_chart e P.iSigma hi d p hpd
      (maximal_chart_actual_immersion P.iSigma hiSmooth hiImm d (hMax hdC))

end KnotHolonomy.ProofExecution20261021.Task0304BallSafePositiveNormalCharts
