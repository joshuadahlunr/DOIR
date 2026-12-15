/// Query execution, validation, cycle detection, eviction, and parallel batches re-exported from `ecrs.query.execution`.
module doir.query.execution;

public import doir.query.runtime : cycleHint, depthHint;
public import ecrs.query.execution : beginReading, buildDependents, demandEach, endReading, evict, find, query, refreshQuery, reportRunning, revalidateStale, running, upToDate;
