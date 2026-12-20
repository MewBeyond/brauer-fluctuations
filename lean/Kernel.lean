import Lean.Replay
import Lean.Util.CollectAxioms

/-! Replay the project declarations in a fresh environment with only library imports.
The command takes the empty-start build directory as its sole argument. -/

open Lean

private def localModule (n : Name) : Bool :=
  (`Fluct).isPrefixOf n || n == `Conventions

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected a build directory"
  initSearchPath (← findSysroot)
  let mut libs : Array Import := #[]
  let mut modules : NameSet := {}
  let mut required : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  let mut repeats := 0
  let root := System.FilePath.mk dir
  let files ← (root / "Fluct").readDir
  let mut entries : Array (Name × System.FilePath) := #[]
  for fn in (files.qsort fun a b => a.fileName < b.fileName) do
    unless fn.path.extension == some "olean" do continue
    let mod := ("Fluct." ++ fn.fileName.dropRight 6).toName
    entries := entries.push (mod, fn.path)
  entries := entries.push (`Conventions, root / "Conventions.olean")
  for (mod, path) in entries do
    modules := modules.insert mod
    let (data, _) ← readModuleData path
    for dep in data.imports do
      if localModule dep.module then
        required := required.insert dep.module
      else if !libs.any (fun i => i.module == dep.module) then
        libs := libs.push dep
    for c in data.constants do
      match c with
      | .thmInfo _ => proofs := proofs+1
      | .defnInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throw <| IO.userError s!"unexpected declaration {c.name}"
      if let some prev := decls[c.name]? then
        let .thmInfo a := c | throw <| IO.userError s!"repeated non-theorem {c.name}"
        let .thmInfo b := prev | throw <| IO.userError s!"type conflict for {c.name}"
        unless a.type.equal b.type && a.levelParams == b.levelParams && a.value.equal b.value do
          throw <| IO.userError s!"inconsistent theorems {c.name}"
        repeats := repeats+1
        continue
      decls := decls.insert c.name c
  for m in required do
    unless modules.contains m do throw <| IO.userError s!"missing dependency {m}"
  let base ← importModules libs {} (trustLevel := 0)
  for name in base.header.moduleNames do
    if localModule name then throw <| IO.userError s!"library contains {name}"
  for (name, _) in decls do
    if base.contains name then throw <| IO.userError s!"name already present {name}"
  let verified ← Lean.Environment.replay decls base
  for (name, _) in decls do
    unless verified.contains name do throw <| IO.userError s!"missing declaration {name}"
  for key in [`Fluct.AC, `Fluct.incl, `Fluct.Weil,
      `Fluct.Standard.ComplexWeil, `Fluct.Standard.logLoss, `Fluct.loss,
      `Fluct.single, `Fluct.total, `Fluct.special,
      `Fluct.Standard.removed, `Fluct.TorsionRoot, `Fluct.degQ,
      `Fluct.leadingSet, `Fluct.unitHeight, `Fluct.BiluGunHong,
      `Fluct.fixed, `Fluct.block, `Fluct.proj,
      `Fluct.ramanujan, `Fluct.GoodPair, `Fluct.disc,
      `Fluct.blockDisc, `Fluct.fixDisc, `Fluct.RankBudget,
      `Fluct.Law, `Fluct.Control, `Fluct.globalConstant,
      `Fluct.tailConstant, `Fluct.complexity, `Fluct.error,
      `Fluct.MeanResults, `Fluct.Results, `Fluct.PeriodicResults,
      `Fluct.ZeroResults, `Fluct.Equivariant, `Fluct.Equivariant.recovered,
      `Fluct.Equivariant.torsionCount, `Fluct.artinExponent, `Fluct.surfaceDisc,
      `Fluct.ArtinTate, `Fluct.SurfaceInputs, `Fluct.Tower,
      `Fluct.Tower.Lang, `Fluct.Fibres, `Fluct.Fibres.tamagawa,
      `Fluct.HeightInputs, `Fluct.Regulator, `Fluct.normalizedReg,
      `Fluct.tracePoly, `Fluct.TraceWeights, `Fluct.Standard.eulerL,
      `Fluct.Standard.fullValue, `Fluct.LeadingBSD, `Fluct.BSDInputs,
      `Fluct.bsdExponent, `Fluct.Standard.Article, `Fluct.Example.shear,
      `Fluct.Example.sizes, `Fluct.Example.tower, `Fluct.Example.components,
      `Fluct.Example.half, `Fluct.Example.reg, `Fluct.Standard.complex_lift,
      `Fluct.Standard.integer_bound, `Fluct.integer_evaluation, `Fluct.primitive_evaluation,
      `Fluct.torsion_sum, `Fluct.primitive_charge, `Fluct.dirichlet,
      `Fluct.denominator_unique, `Fluct.analytic_mean, `Fluct.short_bound,
      `Fluct.ramanujan_projection, `Fluct.block_saturated, `Fluct.Standard.block_iff,
      `Fluct.Standard.kernel_orthogonal, `Fluct.Standard.adjoint, `Fluct.exact_rank,
      `Fluct.fixed_nondeg, `Fluct.projection_index, `Fluct.disc_matrix,
      `Fluct.disc_pull, `Fluct.block_determinant, `Fluct.fixed_determinant,
      `Fluct.active_determinant, `Fluct.rank_budget, `Fluct.projection_charge,
      `Fluct.disc_charge, `Fluct.RankBudget.energy, `Fluct.RankBudget.tail,
      `Fluct.square_identity, `Fluct.gcd_identity, `Fluct.Gal.weighted_row,
      `Fluct.Gal.large_local, `Fluct.Gal.rectangular, `Fluct.Gal.mertens,
      `Fluct.weighted_gal, `Fluct.ordinary_gal, `Fluct.Standard.primitive_height,
      `Fluct.Weil.degree, `Fluct.Weil.conjugates, `Fluct.height_bound,
      `Fluct.log_cancellation, `Fluct.tau_submultiplicative, `Fluct.moment_series,
      `Fluct.analytic_tail, `Fluct.cut_decay, `Fluct.wide_decay,
      `Fluct.tail_uniform, `Fluct.tail_square, `Fluct.tail_wide,
      `Fluct.global_tail_uniform, `Fluct.global_constant, `Fluct.Law.envelope,
      `Fluct.control_of_law, `Fluct.mean_bound, `Fluct.dyadic_count,
      `Fluct.finite_energy, `Fluct.global_square, `Fluct.classical_square,
      `Fluct.global_tail, `Fluct.global_count, `Fluct.Control.mean_results,
      `Fluct.Control.results, `Fluct.periodic_results, `Fluct.exponent_nonnegative,
      `Fluct.separated_roots, `Fluct.zero_results, `Fluct.Equivariant.lang,
      `Fluct.Equivariant.descent, `Fluct.Equivariant.coindex_dvd, `Fluct.Equivariant.count_product,
      `Fluct.Equivariant.trace_coindex, `Fluct.Standard.artin_iff, `Fluct.Standard.intersection_det,
      `Fluct.Standard.surface_torsion, `Fluct.surface_determinant, `Fluct.artin_correction,
      `Fluct.surface_control, `Fluct.surface_mean, `Fluct.surface,
      `Fluct.trivial_torsion, `Fluct.elliptic, `Fluct.elliptic_mean,
      `Fluct.degree_one, `Fluct.degree_one_point, `Fluct.ratio_control,
      `Fluct.deviation_count, `Fluct.elliptic_convergence, `Fluct.Fibres.identity_index,
      `Fluct.Fibres.embed_index, `Fluct.HeightInputs.lift, `Fluct.HeightInputs.good,
      `Fluct.determinant_comparison, `Fluct.regulator_comparison, `Fluct.regulator_log,
      `Fluct.regulator_lower, `Fluct.arithmetic_torsion, `Fluct.trace_dual,
      `Fluct.leading_limit, `Fluct.Standard.fullValue_iff, `Fluct.bsd_cancellation,
      `Fluct.bsd_degree, `Fluct.abelian_control, `Fluct.abelian_mean,
      `Fluct.abelian, `Fluct.surface_exponent, `Fluct.abelian_exponent,
      `Fluct.surface_zero, `Fluct.abelian_zero, `Fluct.Standard.surface_bounds,
      `Fluct.Standard.elliptic_bounds, `Fluct.Standard.abelian_bounds, `Fluct.Standard.surface_finite_order,
      `Fluct.Standard.abelian_finite_order, `Fluct.Example.descent_test, `Fluct.Example.model,
      `Fluct.Example.constant_card, `Fluct.Example.lang, `Fluct.Example.point_polynomial,
      `Fluct.Example.tamagawa, `Fluct.Example.integral_height, `Fluct.Example.positive_trace_model,
      `Fluct.Example.explicit_normalization] do
    unless decls.contains key do throw <| IO.userError s!"missing result {key}"
  let task : Lean.CollectAxioms.M Unit := do
    for (name, _) in decls do
      Lean.CollectAxioms.collect name
  let (_, s) := (task.run verified).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless s.axioms.size == allowed.size && allowed.all s.axioms.contains do
    throw <| IO.userError s!"unexpected foundation list {s.axioms}"
  IO.println s!"Kernel replay OK for {modules.toList.length} modules, {decls.size} distinct declarations and {proofs} theorem entries. Exact repeats = {repeats}."
  IO.println "All replayed declarations together use [propext, Classical.choice, Quot.sound]."
