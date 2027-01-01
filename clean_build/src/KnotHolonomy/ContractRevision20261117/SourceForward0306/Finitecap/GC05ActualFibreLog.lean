import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC05FromGC04
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
open GC03 GC04
theorem actual_fibre_log {m : ℕ} (g : MetricCoeff m) (K I O : Set (Coord m))
    (hK : IsCompact K) (hKI : K ⊆ I) (hi : IsOpen I) (hio : I ⊆ O) (ho : IsOpen O)
    (hs : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) O)
    (hp : ∀ q ∈ O, (g q).PosDef) (p : Coord m) (pk : p ∈ K) :
    let D := buildGC03 g K I O hK hKI hi hio ho hs hp
    ∃ e : OpenPartialHomeomorph (Coord m) (Coord m), (e : Coord m → Coord m) = normalizedExp D p (D.time/2) ∧
      0 ∈ e.source ∧ p ∈ e.target ∧ e.symm p = 0 ∧ ContDiffAt ℝ ∞ (e.symm : Coord m → Coord m) p ∧
      HasFDerivAt (e.symm : Coord m → Coord m) (ContinuousLinearMap.id ℝ (Coord m)) p := by
  let D := buildGC03 g K I O hK hKI hi hio ho hs hp
  let A := buildGC04 D hKI hi hio
    (fun q hq i j => ((hs i j) q (hio hq)).contDiffAt (ho.mem_nhds (hio hq)))
    (fun q hq => (hp q (hio hq)).det_pos.ne')
  let b := D.time/2
  let P := fun v : Coord m => ((p,b⁻¹ • v),b)
  have ht : b ∈ Ioo (-D.time) D.time := ⟨by dsimp [b]; linarith [D.time_pos],half_lt_self D.time_pos⟩
  have hz : P 0 ∈ Metric.thickening D.radius (phaseZero K) ×ˢ Ioo (-D.time) D.time :=
    ⟨by simpa [P] using (in_tube (v := (0 : Coord m)) pk (by simpa using D.radius_pos)),ht⟩
  have C : ContDiffAt ℝ ∞ (normalizedExp D p b) 0 :=
    (((A.joint_smooth _ hz).contDiffAt ((Metric.isOpen_thickening.prod isOpen_Ioo).mem_nhds hz)).comp 0
      (show ContDiffAt ℝ ∞ P 0 by dsimp [P]; fun_prop)).fst
  let L := ContinuousLinearEquiv.refl ℝ (Coord m)
  have H : HasFDerivAt (normalizedExp D p b) L.toContinuousLinearMap 0 := A.velocity p pk
  have strict : HasStrictFDerivAt (normalizedExp D p b) L.toContinuousLinearMap 0 := by
    rw [←H.fderiv]; exact C.hasStrictFDerivAt (by simp)
  let e := strict.toOpenPartialHomeomorph (normalizedExp D p b)
  have ef : (e : Coord m → Coord m) = normalizedExp D p b := strict.toOpenPartialHomeomorph_coe
  have src : 0 ∈ e.source := strict.mem_toOpenPartialHomeomorph_source
  have base : e 0 = p := by rw [ef]; exact A.zero p pk
  have tgt : p ∈ e.target := base ▸ e.map_source src
  have inv : e.symm p = 0 := base ▸ e.left_inv src
  refine ⟨e,ef,src,tgt,inv,?_,?_⟩
  · apply e.contDiffAt_symm (f₀' := L) tgt
    · simpa only [inv,ef] using H
    · simpa only [inv,ef] using C
  · apply e.hasFDerivAt_symm (f' := L) tgt
    simpa only [inv,ef] using H
#print axioms actual_fibre_log
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
