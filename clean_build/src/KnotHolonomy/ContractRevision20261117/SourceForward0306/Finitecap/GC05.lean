import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC05GluedInverse
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC05CompactInjectivity
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open GC03 GC04 GC05
structure GC05Data {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)} (D : GC03Data g K I O) where
  radius : ℝ
  positive : 0 < radius
  targetRadius : ℝ
  targetPositive : 0 < targetRadius
  chart : OpenPartialHomeomorph (Phase m) (Phase m)
  forward : (chart : Phase m → Phase m) = endpointPair D
  source_eq : chart.source = Metric.thickening radius (phaseZero K)
  target_eq : chart.target = endpointPair D '' chart.source
  target_uniform : Metric.thickening targetRadius ((fun p => (p,p)) '' K) ⊆ chart.target
  tube_bound : ∀ z ∈ chart.source, z.1 ∈ I ∧
    (z.1,(D.time/2)⁻¹ • z.2) ∈ Metric.thickening D.radius (phaseZero K)
  target_box : chart.target ⊆ I ×ˢ I
  smooth_forward : ContDiffOn ℝ ∞ (endpointPair D) chart.source
  smooth_inverse : ContDiffOn ℝ ∞ (chart.symm : Phase m → Phase m) chart.target
namespace GC05
def buildGC05 {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)} (D : GC03Data g K I O)
    (A : GC04Data D) (hK : IsCompact K) (hKI : K ⊆ I) (hi : IsOpen I) (hio : I ⊆ O)
    (hs : ∀ p ∈ I, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p)
    (hn : ∀ p ∈ I, (g p).det ≠ 0) : GC05Data D := by
  classical
  apply Classical.choice
  let b := D.time/2
  have ht : b ∈ Ioo (-D.time) D.time := ⟨by dsimp [b]; linarith [D.time_pos],half_lt_self D.time_pos⟩
  let P := fun z : Phase m => (z.1,b⁻¹ • z.2)
  have cp : ContDiff ℝ ∞ P := by dsimp [P]; fun_prop
  let W : Set (Phase m) := (Prod.fst ⁻¹' I) ∩ P ⁻¹' Metric.thickening D.radius (phaseZero K)
  have oW : IsOpen W := (hi.preimage continuous_fst).inter (Metric.isOpen_thickening.preimage cp.continuous)
  have smooth (z : Phase m) (hz : z ∈ W) : ContDiffAt ℝ ∞ (endpointPair D) z := by
    have h := (A.joint_smooth (P z,b) ⟨hz.2,ht⟩).contDiffAt
      ((Metric.isOpen_thickening.prod isOpen_Ioo).mem_nhds ⟨hz.2,ht⟩)
    have c : ContDiffAt ℝ ∞ (fun x => (P x,b)) z := cp.contDiffAt.prodMk contDiffAt_const
    have cf := (h.comp z c).fst
    exact contDiffAt_fst.prodMk cf
  let S := W ∩ interior {z | IsUnit (fderiv ℝ (endpointPair D) z)}
  have os : IsOpen S := oW.inter isOpen_interior
  have incl : phaseZero K ⊆ S := by
    rintro _ ⟨p,hp,rfl⟩
    have hw : (p,0) ∈ W := ⟨hKI hp,by simpa [P] using (in_tube (v := (0 : Coord m)) hp (by simpa using D.radius_pos))⟩
    refine ⟨hw,mem_interior_iff_mem_nhds.mpr ?_⟩
    have H : HasFDerivAt (endpointPair D) (diagonalLinear m).toContinuousLinearMap (p,0) :=
      (hasFDerivAt_fst (𝕜 := ℝ)).prodMk (joint_zero_derivative D hio p hp (hs _ (hKI hp)) (hn _ (hKI hp)) b
        (half_pos D.time_pos) ht.2)
    change (fderiv ℝ (endpointPair D) ⁻¹' {L : Phase m →L[ℝ] Phase m | IsUnit L}) ∈ 𝓝 (p,0)
    apply ((smooth _ hw).continuousAt_fderiv (by simp)).preimage_mem_nhds
    apply Units.isOpen.mem_nhds
    rw [H.fderiv]
    exact (diagonalLinear m).toUnit.isUnit
  have hc : IsCompact (phaseZero K) := hK.image (continuous_id.prodMk continuous_const)
  obtain ⟨r,hr,rs⟩ := hc.exists_thickening_subset_open os incl
  obtain ⟨d,hd,_,hinj⟩ := compact_endpoint_injective D hK hi hio hs hn
  let δ := min r d
  have hδ : 0 < δ := lt_min hr hd
  let U := Metric.thickening δ (phaseZero K)
  have us : U ⊆ S := (Metric.thickening_mono (min_le_left _ _) _).trans rs
  have iu : InjOn (endpointPair D) U := hinj.mono (Metric.thickening_mono (min_le_right _ _) _)
  have dfs (x : Phase m) (hx : x ∈ U) : ContDiffAt ℝ ∞ (endpointPair D) x ∧
      ∃ L : Phase m ≃L[ℝ] Phase m, HasFDerivAt (endpointPair D) L.toContinuousLinearMap x := by
    have cx := smooth _ (us hx).1
    have hu : IsUnit (fderiv ℝ (endpointPair D) x) := (interior_subset (s := {z | IsUnit (fderiv ℝ (endpointPair D) z)}) (us hx).2)
    refine ⟨cx,ContinuousLinearEquiv.ofUnit hu.unit,?_⟩
    convert (cx.differentiableAt (by simp)).hasFDerivAt using 1
    exact hu.unit_spec
  have H := glued_inverse (endpointPair D) U Metric.isOpen_thickening iu dfs
  let e := H.choose
  obtain ⟨ef,es,et,cs,ct⟩ := H.choose_spec
  have dg : ((fun p => (p,p)) '' K) ⊆ e.target := by
    rintro _ ⟨p,hp,rfl⟩
    have hz : (p,0) ∈ e.source := es ▸ in_tube hp (by simpa using hδ)
    have ep : e (p,0) = (p,p) := by rw [ef]; exact Prod.ext rfl (A.zero p hp)
    change (p,p) ∈ e.target
    rw [←ep]; exact e.map_source hz
  have tc := (hK.image (continuous_id.prodMk continuous_id)).exists_thickening_subset_open e.open_target dg
  let η := tc.choose
  refine ⟨⟨δ,hδ,η,tc.choose_spec.1,e,ef,es,?_,tc.choose_spec.2,?_,?_,?_,ct⟩⟩
  · rw [es]; exact et
  · intro z hz; exact (us (es ▸ hz)).1
  · rintro _ hy
    rw [et] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    have hw := (us hz).1
    exact ⟨hw.1,D.chart_bound _ hw.2 b ⟨ht.1.le,ht.2.le⟩⟩
  · rw [es]; exact cs
#print axioms buildGC05
end GC05
end KnotHolonomy.ContractRevision20261117.SourceForward0306
