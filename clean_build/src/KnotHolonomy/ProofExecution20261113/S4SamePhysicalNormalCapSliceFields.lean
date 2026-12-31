import KnotHolonomy.ProofExecution20261113.S4SamePhysicalNormalCapReadback
import KnotHolonomy.ProofExecution20261113.S4ActualNormalCoordinateVectorFields

noncomputable section
open Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped _root_.Topology BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4SamePhysicalNormalCapSliceFields


private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B711:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_23dcb56f9cbe_B711_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

private theorem physical_read_smooth_on_range (c : Bool) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞
      (fun q : S4 => if c then RoundS4CyclicGeometry.chartInfinityOPH q
        else RoundS4CyclicGeometry.chartZeroOPH q) (Set.range (sphereMap c)) := by
  have hCharts := S4StereographicTransitionPositive.actual_chart_transition
  cases c
  · change ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ RoundS4CyclicGeometry.chartZeroOPH
      (Set.range (sphereMap false))
    apply RoundS4CyclicGeometry.chartZeroOPH_smooth.mono
    rintro _ ⟨t, rfl⟩
    rw [← hCharts.1, ← RoundS4CyclicGeometry.chartZeroOPH_inverse_literal]
    exact RoundS4CyclicGeometry.chartZeroOPH.map_target (by simp [RoundS4CyclicGeometry.chartZero_target])
  · change ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ RoundS4CyclicGeometry.chartInfinityOPH
      (Set.range (sphereMap true))
    apply RoundS4CyclicGeometry.chartInfinityOPH_smooth.mono
    rintro _ ⟨t, rfl⟩
    rw [← hCharts.2.1, ← RoundS4CyclicGeometry.chartInfinityOPH_inverse_literal]
    exact RoundS4CyclicGeometry.chartInfinityOPH.map_target
      (by simp [RoundS4CyclicGeometry.chartInfinity_target])

private theorem angle_cap_isOpen (p : S4) (r : ℝ) :
    IsOpen {q : S4 | InnerProductGeometry.angle (p : E5) (q : E5) < r} := by
  have hPair : Continuous (fun q : S4 => ((p : E5), (q : E5))) :=
    continuous_const.prodMk continuous_subtype_val
  have hAngle : Continuous (fun q : S4 => InnerProductGeometry.angle (p : E5) (q : E5)) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    have hAt : ContinuousAt (fun t : E5 × E5 => InnerProductGeometry.angle t.1 t.2)
        ((p : E5), (q : E5)) :=
      InnerProductGeometry.continuousAt_angle (ne_zero_of_mem_unit_sphere p)
        (ne_zero_of_mem_unit_sphere q)
    have hPairAt : ContinuousAt (fun t : S4 => ((p : E5), (t : E5))) q :=
      hPair.continuousAt
    exact ContinuousAt.comp_of_eq (f := fun t : S4 => ((p : E5), (t : E5)))
      (x := q) hAt hPairAt rfl
  exact isOpen_lt hAngle continuous_const

run_cmd recordBoundary "PHYSICAL_BRANCH_READ_AND_OPEN_ACTUAL_CAP"

private theorem smooth_fixed_slice_with_derivative {Ba Y : Set E4}
    (hBa : IsOpen Ba) (hY : IsOpen Y) {y : E4} (hy : y ∈ Y)
    (F : E4 × E4 → E4) (hF : ContDiffOn ℝ ∞ F (Ba ×ˢ Y)) :
    ContDiffOn ℝ ∞ (fun x : E4 => F (x, y)) Ba ∧
      ∀ x ∈ Ba, ∀ v : E4,
        fderiv ℝ (fun t : E4 => F (t, y)) x v = fderiv ℝ F (x, y) (v, (0 : E4)) := by
  let slice : E4 → E4 × E4 := fun x => (x, y)
  have hSlice : ContDiff ℝ ∞ slice := contDiff_id.prodMk contDiff_const
  have hMaps : Set.MapsTo slice Ba (Ba ×ˢ Y) := fun _ hx => ⟨hx, hy⟩
  refine ⟨hF.comp hSlice.contDiffOn hMaps, ?_⟩
  intro x hx v
  have hdF : DifferentiableAt ℝ F (x, y) :=
    (hF.differentiableOn (by simp) (x, y) ⟨hx, hy⟩).differentiableAt
      ((hBa.prod hY).mem_nhds ⟨hx, hy⟩)
  have hdSlice : HasFDerivAt slice
      ((ContinuousLinearMap.id ℝ E4).prod (0 : E4 →L[ℝ] E4)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  have hEq := (hdF.hasFDerivAt.comp x hdSlice).fderiv
  exact congrArg (fun d' : E4 →L[ℝ] E4 => d' v) hEq

run_cmd recordBoundary "JOINT_DERIVATIVE_EXACTLY_RESTRICTS_TO_FIRST_SLOT"

theorem the_same_joint_normal_inverse_supplies_the_concrete_slice_fields :
  ∀ (c : Bool) (r : ℝ), 0 < r → r < Real.pi / 2 →
  ∀ (O Y : Set E4), IsOpen Y → ∀ (N : E4 × E4 → S4),
    (∀ z : E4 × E4, (N z : E5) = Real.cos ‖z.1‖ • ((sphereMap c z.2 : S4) : E5) +
      Real.sinc ‖z.1‖ • ((conformalFactor z.2)⁻¹ • ambientDerivative c z.2 z.1)) →
  let Ba := Metric.ball (0 : E4) r;
  let Ω := Ba ×ˢ Y;
  let physicalRead := fun q : S4 => if c then RoundS4CyclicGeometry.chartInfinityOPH q else
    RoundS4CyclicGeometry.chartZeroOPH q;
  let F := fun z : E4 × E4 => physicalRead (N z);
  let S := fun z : E4 × E4 => (F z, z.2);
  let V := S '' Ω;
  IsOpen V → ContDiffOn ℝ ∞ F Ω →
  (∀ z ∈ Ω, F z ∈ O ∧ sphereMap c (F z) = N z) →
  ∀ (Linv : E4 × E4 → E4 × E4), ContDiffOn ℝ ∞ Linv V →
  (∀ z ∈ Ω, Linv (S z) = z) →
  (∀ w ∈ V, Linv w ∈ Ω ∧ S (Linv w) = w ∧ (Linv w).2 = w.2) →
  ∀ y ∈ Y,
  let Fn := fun x : E4 => F (x,y);
  let Nn := fun x : E4 => N (x,y);
  let C := Nn '' Ba;
  let L := fun q : S4 => (Linv (physicalRead q,y)).1;
  IsOpen C ∧ ContMDiffOn (𝓡 4) 𝓘(ℝ,E4) ∞ L C ∧
  (∀ x ∈ Ba, L (Nn x) = x) ∧
  (∀ q ∈ C, L q ∈ Ba ∧ Nn (L q) = q) ∧
  ContDiffOn ℝ ∞ Fn Ba ∧ Set.MapsTo Fn Ba O ∧
  (∀ x ∈ Ba, ∀ v : E4, fderiv ℝ Fn x v = fderiv ℝ F (x,y) (v,(0 : E4))) ∧
  let b := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let D := fun x : E4 => fderiv ℝ (fun z : E4 => (Nn z : E5)) x;
  let G : E4 → Matrix (Fin 4) (Fin 4) ℝ := fun x i j => inner ℝ (D x (b i)) (D x (b j));
  let gi := fun (i j : Fin 4) (x : E4) => (@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (G x)) i j;
  let d := fun (i : Fin 4) (f : E4 → ℝ) (x : E4) => fderiv ℝ f x (b i);
  let Γ := fun (k i j : Fin 4) (x : E4) => (1 / 2 : ℝ) * ∑ l : Fin 4,
    gi k l x * (d i (fun z => G z j l) x + d j (fun z => G z i l) x - d l (fun z => G z i j) x);
  let col := fun (i : Fin 4) (y : E4) => S4NativeProjectedConnection.tangentProjection (Nn y) (D y (b i));
  ∀ x ∈ Ba,
  let r₀ := (‖x‖ + r) / 2;
  let B₀ := Metric.ball (0 : E4) r₀;
  0 < r₀ ∧ r₀ < r ∧ x ∈ B₀ ∧
  ∃ W : Fin 4 → S4NativeProjectedConnection.NativeVectorField,
    (∀ j, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun q : S4 => Bundle.TotalSpace.mk' E4 q (W j q))) ∧
    (∀ j, ContMDiff (𝓡 4) 𝓘(ℝ,E5) ∞ (S4NativeProjectedConnection.ambientField (W j))) ∧
    (∀ y ∈ B₀, ∀ j, W j (Nn y) = col j y) ∧
    (∀ y ∈ B₀, ∀ i j,
      S4NativeProjectedConnection.projectedConnection (W j) (Nn y) (col i y) =
        ∑ k : Fin 4, Γ k i j y • col k y) ∧
    (∀ y ∈ B₀, ∀ i j, _root_.VectorField.mlieBracket (𝓡 4) (W i) (W j) (Nn y) = 0) := by
  intro c r hr hrHalf O Y hY N hN Ba Ω physicalRead F S V _ hF hChart Linv hLinv hLinvLeft _ y hy Fn Nn C L
  have hGeom :=
    S4SamePhysicalNormalCapReadback.the_same_native_normal_coordinates_supply_the_exact_spherical_cap_and_chart_range
      c r hr hrHalf O Y N F hN hChart y hy
  obtain ⟨⟨e, he⟩, hImage, hRange, _⟩ := hGeom
  change C = {q : S4 | InnerProductGeometry.angle (sphereMap c y : E5) (q : E5) < r} at hImage
  have hOpenC : IsOpen C := hImage.symm ▸ angle_cap_isOpen (sphereMap c y) r
  have hCRange : C ⊆ Set.range (sphereMap c) := by
    rw [hImage]
    exact hRange
  have hRead : ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ physicalRead C :=
    (physical_read_smooth_on_range c).mono hCRange
  have hPair : ContMDiffOn (𝓡 4) 𝓘(ℝ, E4 × E4) ∞
      (fun q : S4 => (physicalRead q, y)) C :=
    hRead.prodMk_space contMDiffOn_const
  have hMaps : Set.MapsTo (fun q : S4 => (physicalRead q, y)) C V := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  have hFst : ContMDiff 𝓘(ℝ, E4 × E4) 𝓘(ℝ, E4) ∞ (Prod.fst : E4 × E4 → E4) :=
    contDiff_fst.contMDiff
  have hLSmooth : ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ L C :=
    hFst.comp_contMDiffOn (hLinv.contMDiffOn.comp hPair hMaps)
  have hLeft (x : E4) (hx : x ∈ Ba) : L (Nn x) = x :=
    congrArg Prod.fst (hLinvLeft (x, y) ⟨hx, hy⟩)
  have hRight : ∀ q ∈ C, L q ∈ Ba ∧ Nn (L q) = q := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hLeft x hx]
    exact ⟨hx, rfl⟩
  obtain ⟨hFn, hdFn⟩ := smooth_fixed_slice_with_derivative Metric.isOpen_ball hY hy F hF
  have hFnO : Set.MapsTo Fn Ba O := fun x hx => (hChart (x, y) ⟨hx, hy⟩).1
  run_tac do liftM (recordBoundary "LITERAL_SAME_CAP_INVERSE_AND_FIRST_SLOT_DERIVATIVE")
  have hNn (x : E4) : (Nn x : E5) =
      Real.cos ‖x‖ • (sphereMap c y : E5) +
        Real.sinc ‖x‖ • ((e x : (ℝ ∙ (sphereMap c y : E5))ᗮ) : E5) := by
    rw [he x]
    exact hN (x, y)
  have hFields :=
    S4ActualNormalCoordinateVectorFields.the_actual_normal_coordinate_fields_extend_smoothly_and_commute_on_the_same_smaller_cap
      (sphereMap c y) e Nn hNn r hr hrHalf L hOpenC hLSmooth hLeft
  exact ⟨hOpenC, hLSmooth, hLeft, hRight, hFn, hFnO, hdFn, hFields⟩

run_cmd recordBoundary "ACTUAL_SMALLER_SLICE_FIELDS"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SamePhysicalNormalCapSliceFields
