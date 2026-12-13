FROM ubuntu:24.04@sha256:33ceb71981b602c1a7443a53469e4dba065f7503eab3078a2d7a57a2ab987517
RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
    ca-certificates curl git python3 zstd unzip make gcc libc6-dev && rm -rf /var/lib/apt/lists/*
RUN curl --fail --location --retry 3 https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst -o /tmp/lean.zst && \
    echo '2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb  /tmp/lean.zst' | sha256sum -c - && \
    mkdir /opt/lean && tar --zstd -xf /tmp/lean.zst --strip-components=1 -C /opt/lean && rm /tmp/lean.zst
ENV PATH="/opt/lean/bin:${PATH}"
RUN mkdir /home/ubuntu/work && chown ubuntu:ubuntu /home/ubuntu/work
USER ubuntu
WORKDIR /home/ubuntu
RUN lean --version && lake --version
