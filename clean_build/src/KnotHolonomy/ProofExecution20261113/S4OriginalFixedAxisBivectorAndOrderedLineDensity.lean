import KnotHolonomy.ProofExecution20261113.S4OriginalFixedAxisLineCurvatureOnChartOverlaps
import KnotHolonomy.ProofExecution20261113.S4ActualNormalChartsMatchTheFixedAxisTube
import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure

noncomputable section
open Bundle Manifold Module
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped BigOperators InnerProductSpace _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4OriginalFixedAxisBivectorAndOrderedLineDensity

universe u

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B769:{label}:NOT_PASS {← IO.monoMsNow}"
  let err ← IO.getStderr
  err.putStrLn message
  err.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_dbe5405ca2ae_B769_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev S4 := S4StereographicMetric.S4
private abbrev E5 := S4StereographicMetric.E5

private theorem round_coordinate (p : S4) (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (hb : ∀ i j, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)
    (v : TangentSpace (𝓡 4) p) (i : Fin 4) :
    b.repr v i = S4StereographicMetric.roundInner p (b i) v := by
  let inc : TangentSpace (𝓡 4) p →ₗ[ℝ] E5 :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : E5)).toLinearMap.comp
      (mfderiv (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) p).toLinearMap
  let φ := (innerSL ℝ (inc (b i))).toLinearMap.comp inc
  have hφ (w : TangentSpace (𝓡 4) p) :
      φ w = S4StereographicMetric.roundInner p (b i) w := rfl
  calc
    _ = (∑ j : Fin 4, b.repr v j • φ (b j)) := by
      symm
      rw [Finset.sum_eq_single i]
      · simp [hφ, hb]
      · intro j _ hj
        simp [hφ, hb, Ne.symm hj]
      · simp
    _ = φ (∑ j : Fin 4, b.repr v j • b j) := by
      rw [map_sum]
      simp only [map_smul]
    _ = φ v := congrArg (fun w => φ w) (b.sum_repr v)
    _ = _ := hφ v

private theorem sum_four {W : Type*} [AddCommMonoid W] (f : Fin 4 → W) :
    (∑ i : Fin 4, f i) = f 0 + f 1 + f 2 + f 3 := by
  simp [Fin.sum_univ_succ, add_assoc]

private theorem two_slot_determinant {n : ℕ} {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V [⋀^Fin (n + 2)]→ₗ[ℝ] W) (tail : Fin n → V)
    (x y : V) (s₀ s₁ t₀ t₁ : ℝ) :
    f (Fin.cons (s₀ • x + s₁ • y) (Fin.cons (t₀ • x + t₁ • y) tail)) =
      (s₀ * t₁ - s₁ * t₀) • f (Fin.cons x (Fin.cons y tail)) := by
  let tuple (u v : V) : Fin (n + 2) → V := Fin.cons u (Fin.cons v tail)
  let eval (u v : V) : W := f (tuple u v)
  have hUpdate₀ (u v w : V) : Function.update (tuple u v) 0 w = tuple w v := by
    unfold tuple
    rw [Fin.update_cons_zero]
  have hUpdate₁ (u v w : V) :
      Function.update (tuple u v) (Fin.succ (0 : Fin (n + 1))) w = tuple u w := by
    unfold tuple
    rw [← Fin.cons_update, Fin.update_cons_zero]
  have hAdd₀ (u v w : V) : eval (u + v) w = eval u w + eval v w := by
    simpa only [eval, hUpdate₀] using
      f.map_update_add (tuple 0 w) 0 u v
  have hAdd₁ (u v w : V) : eval u (v + w) = eval u v + eval u w := by
    simpa only [eval, hUpdate₁] using
      f.map_update_add (tuple u 0) (Fin.succ (0 : Fin (n + 1))) v w
  have hSmul₀ (c : ℝ) (u v : V) : eval (c • u) v = c • eval u v := by
    simpa only [eval, hUpdate₀] using
      f.map_update_smul (tuple 0 v) 0 c u
  have hSmul₁ (c : ℝ) (u v : V) : eval u (c • v) = c • eval u v := by
    simpa only [eval, hUpdate₁] using
      f.map_update_smul (tuple u 0) (Fin.succ (0 : Fin (n + 1))) c v
  have hDiag (u : V) : eval u u = 0 :=
    f.map_eq_zero_of_eq (tuple u u)
      (i := 0) (j := Fin.succ (0 : Fin (n + 1))) rfl (by
        intro h
        have hh := congrArg Fin.val h
        simp at hh)
  have hAnti : eval y x = -eval x y := by
    have h := hDiag (x + y)
    simp only [hAdd₀, hAdd₁, hDiag, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
  change eval (s₀ • x + s₁ • y) (t₀ • x + t₁ • y) = (s₀ * t₁ - s₁ * t₀) • eval x y
  simp only [hAdd₀, hAdd₁, hSmul₀, hSmul₁, hDiag, smul_zero, zero_add, add_zero, smul_smul]
  rw [hAnti]
  rw [sub_smul, smul_neg, sub_eq_add_neg]

run_cmd recordBoundary "SAME_TWO_SLOT_DETERMINANT_FOR_ALTERNATING_MAPS"

set_option linter.unusedTactic false in
theorem the_original_fixed_axis_bivector_and_line_density_agree :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q)
  (a b p : S4StereographicMetric.S4)
  (ha : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
  (hb : p ∈ (S4LocalTwistedCharts.fundamentalChart E b).baseSet)
  (d : E.Fiber p ≃ₗᵢ[ℂ] E.Fiber p),
p ∈ RoundS4CyclicGeometry.axis →
let ca := S4LocalTwistedCharts.fundamentalChart E a;
let cb := S4LocalTwistedCharts.fundamentalChart E b;
let bs := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis;
let mat := LinearMap.toMatrixAlgEquiv bs;
let Ma := mat ((ca.continuousLinearMapAt ℂ p).toLinearMap.comp
  (d.toLinearEquiv.toLinearMap.comp (ca.symmL ℂ p).toLinearMap));
let Mb := mat ((cb.continuousLinearMapAt ℂ p).toLinearMap.comp
  (d.toLinearEquiv.toLinearMap.comp (cb.symmL ℂ p).toLinearMap));
let V := TangentSpace (𝓡 4) p;
let E5 := S4StereographicMetric.E5;
let Adapted := fun (b : Module.Basis (Fin 4) ℝ V) =>
  b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p ∧
  (∀ i j, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) ∧
  S4OutwardNativeOrientation.ambientColumn p (b 2) = (EuclideanSpace.single 3 (1 : ℝ) : E5) ∧
  S4OutwardNativeOrientation.ambientColumn p (b 3) = (EuclideanSpace.single 4 (1 : ℝ) : E5);
let Ka := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p ha;
let Kb := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC b p hb;
∀ (ba bb : Module.Basis (Fin 4) ℝ V), Adapted ba → Adapted bb →
  let xa := exteriorPower.ιMulti ℝ 2 ![ba 0,ba 1];
  let xb := exteriorPower.ιMulti ℝ 2 ![bb 0,bb 1];
  xa = xb ∧
  ∀ eigFirst eigOther : ℂ, eigFirst ≠ eigOther →
    Ma = Matrix.diagonal ![eigFirst,eigOther] →
    Mb = Matrix.diagonal ![eigFirst,eigOther] →
    Ka xa 0 0 = Kb xb 0 0 := by
  intro E A hA hC a b p ha hb d _axis ca cb bs mat Ma Mb V E5 Adapted Ka Kb ba bb hBa hBb xa xb
  obtain ⟨hOriA, hRoundA, hA₂, hA₃⟩ := hBa
  obtain ⟨hOriB, hRoundB, hB₂, hB₃⟩ := hBb
  have h₂ : bb 2 = ba 2 := by
    have h := congrArg (S4NativeProjectedConnection.tangentProjection p) (hB₂.trans hA₂.symm)
    simpa only [S4NativeProjectedConnection.projection_values.2] using h
  have h₃ : bb 3 = ba 3 := by
    have h := congrArg (S4NativeProjectedConnection.tangentProjection p) (hB₃.trans hA₃.symm)
    simpa only [S4NativeProjectedConnection.projection_values.2] using h
  let coord (i j : Fin 4) : ℝ := ba.repr (bb i) j
  have hZ₂ (i : Fin 4) (hi : (2 : Fin 4) ≠ i) : coord i 2 = 0 := by
    change ba.repr (bb i) 2 = 0
    rw [round_coordinate p ba hRoundA (bb i) 2, ← h₂, hRoundB]
    simp [hi]
  have hZ₃ (i : Fin 4) (hi : (3 : Fin 4) ≠ i) : coord i 3 = 0 := by
    change ba.repr (bb i) 3 = 0
    rw [round_coordinate p ba hRoundA (bb i) 3, ← h₃, hRoundB]
    simp [hi]
  have hPlane (i : Fin 4) (hi₂ : (2 : Fin 4) ≠ i) (hi₃ : (3 : Fin 4) ≠ i) :
      bb i = coord i 0 • ba 0 + coord i 1 • ba 1 := by
    calc
      _ = ∑ k : Fin 4, coord i k • ba k := (ba.sum_repr (bb i)).symm
      _ = _ := by rw [sum_four, hZ₂ i hi₂, hZ₃ i hi₃, zero_smul, zero_smul, add_zero, add_zero]
  have h₀ := hPlane 0 (by decide) (by decide)
  have h₁ := hPlane 1 (by decide) (by decide)
  run_tac do liftM (recordBoundary "SAME_ACTUAL_NORMALS_AND_TANGENT_PLANE")
  let Δ : ℝ := coord 0 0 * coord 1 1 - coord 0 1 * coord 1 0
  let vol := (S4OutwardRoundVolume.outwardRoundVolume p).toAlternatingMap
  have hAvol : vol ba = 1 := by
    change (S4OutwardRoundVolume.outwardRoundVolume p).toAlternatingMap ba = 1
    rw [(S4OutwardRoundVolume.outwardRoundVolume_exact p).2 ba hOriA hRoundA, Basis.det_self]
  have hBvol : vol bb = 1 := by
    change (S4OutwardRoundVolume.outwardRoundVolume p).toAlternatingMap bb = 1
    rw [(S4OutwardRoundVolume.outwardRoundVolume_exact p).2 bb hOriB hRoundB, Basis.det_self]
  have hBaTuple : Fin.cons (ba 0) (Fin.cons (ba 1) ![ba 2,ba 3]) = (fun k => ba k) := by
    funext k
    fin_cases k <;> rfl
  have hBbTuple : Fin.cons (bb 0) (Fin.cons (bb 1) ![ba 2,ba 3]) = (fun k => bb k) := by
    funext k
    fin_cases k
    · rfl
    · rfl
    · exact h₂.symm
    · exact h₃.symm
  have hVolumes : vol bb = Δ • vol ba := by
    have h := two_slot_determinant vol ![ba 2,ba 3] (ba 0) (ba 1)
      (coord 0 0) (coord 0 1) (coord 1 0) (coord 1 1)
    rw [← h₀, ← h₁, hBaTuple, hBbTuple] at h
    exact h
  have hΔ : Δ = 1 := by
    have h := hVolumes
    rw [hAvol, hBvol, smul_eq_mul, mul_one] at h
    exact h.symm
  have hWedge : xa = xb := by
    symm
    have h := two_slot_determinant (exteriorPower.ιMulti ℝ 2) (![] : Fin 0 → V)
      (ba 0) (ba 1) (coord 0 0) (coord 0 1) (coord 1 0) (coord 1 1)
    change exteriorPower.ιMulti ℝ 2
      ![coord 0 0 • ba 0 + coord 0 1 • ba 1,coord 1 0 • ba 0 + coord 1 1 • ba 1] =
      Δ • xa at h
    rw [← h₀, ← h₁, hΔ, one_smul] at h
    exact h
  run_tac do liftM (recordBoundary "OUTWARD_VOLUME_ONE_AND_SAME_ORIGINAL_BIVECTOR")
  refine ⟨hWedge, ?_⟩
  intro eigFirst eigOther hDistinct hMa hMb
  have hOverlap := S4OriginalFixedAxisLineCurvatureOnChartOverlaps.the_original_ordered_line_curvature_agrees_on_chart_overlaps
    E A hA hC a b p ha hb d
  have hValue : Kb xa 0 0 = Ka xa 0 0 :=
    (hOverlap.2.2.2 (ba 0) (ba 1)).2.2 eigFirst eigOther hDistinct hMa hMb
  rw [← hWedge]
  exact hValue.symm

run_cmd recordBoundary "SAME_ORDERED_LINE_DENSITY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4OriginalFixedAxisBivectorAndOrderedLineDensity
